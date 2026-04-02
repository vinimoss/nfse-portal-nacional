#!/usr/bin/env python3
"""
nfse.py — Emissão de NFS-e via API do Portal Nacional (nfse.gov.br)

Autenticação: mTLS com e-CNPJ (.pfx)
Padrão: DPS XML assinado (XMLDSig), comprimido (gzip) e codificado (base64)

Uso:
  python nfse.py --tomador "Razão Social" --cnpj 00000000000000 \\
                 --valor 1000.00 --descricao "Serviços de X" \\
                 --ano 2026 --mes 4

  python nfse.py  # modo interativo

Configuração:
  Copie config/config.exemplo.json → config/config.json e preencha os dados.
"""

import sys
import json
import os
import re
import gzip
import base64
import hashlib
import tempfile
import datetime
import argparse
from pathlib import Path

import requests
from cryptography.hazmat.primitives.serialization import Encoding, PrivateFormat, NoEncryption
from cryptography.hazmat.primitives.serialization import pkcs12 as pkcs12_serialization


# ──────────────────────────────────────────────
# CAMINHOS
# ──────────────────────────────────────────────

BASE_DIR   = Path(__file__).parent
CONFIG_PATH = BASE_DIR / "config" / "config.json"
SEQ_PATH    = BASE_DIR / "config" / "nfse_seq.json"
SAIDA_DIR   = BASE_DIR / "saida"

SAIDA_DIR.mkdir(exist_ok=True)


# ──────────────────────────────────────────────
# CONFIGURAÇÃO
# ──────────────────────────────────────────────

def carregar_config():
    if not CONFIG_PATH.exists():
        print(f"[ERRO] Arquivo de configuração não encontrado: {CONFIG_PATH}")
        print("       Copie config/config.exemplo.json → config/config.json e preencha os dados.")
        sys.exit(1)
    with open(CONFIG_PATH, encoding="utf-8") as f:
        return json.load(f)


# ──────────────────────────────────────────────
# CERTIFICADOS
# ──────────────────────────────────────────────

def extrair_certs_pfx(pfx_path, pfx_senha):
    """Extrai .crt e .key temporários a partir do .pfx (e-CNPJ)."""
    with open(pfx_path, "rb") as f:
        pfx_data = f.read()
    pwd = pfx_senha.encode("utf-8") if isinstance(pfx_senha, str) else pfx_senha
    private_key, certificate, _chain = pkcs12_serialization.load_key_and_certificates(
        pfx_data, pwd
    )
    if private_key is None or certificate is None:
        raise ValueError("PFX inválido ou senha incorreta.")
    cert_pem = certificate.public_bytes(Encoding.PEM)
    key_pem  = private_key.private_bytes(Encoding.PEM, PrivateFormat.PKCS8, NoEncryption())
    tmp_crt  = tempfile.NamedTemporaryFile(delete=False, suffix=".crt")
    tmp_key  = tempfile.NamedTemporaryFile(delete=False, suffix=".key")
    tmp_crt.write(cert_pem)
    tmp_key.write(key_pem)
    tmp_crt.close()
    tmp_key.close()
    return tmp_crt.name, tmp_key.name


def _unlink_temp(path):
    if not path:
        return
    try:
        os.unlink(path)
    except OSError:
        pass


def _verify_ssl_bundle():
    """CA bundle para HTTPS (evita falhas de cadeia em macOS)."""
    try:
        import certifi
        return certifi.where()
    except Exception:
        return True


# ──────────────────────────────────────────────
# SEQUENCIAL DPS
# ──────────────────────────────────────────────

def _proximo_n_dps():
    """Retorna e persiste o próximo número sequencial de DPS."""
    ultimo = 0
    if SEQ_PATH.exists():
        try:
            ultimo = int(json.loads(SEQ_PATH.read_text()).get("ultimo", 0))
        except Exception:
            pass
    proximo = ultimo + 1
    SEQ_PATH.write_text(json.dumps({"ultimo": proximo}))
    return proximo


# ──────────────────────────────────────────────
# DPS XML
# ──────────────────────────────────────────────

def _build_dps_xml(cfg, tomador, valor, descricao, ano, mes):
    """
    Constrói o XML DPS (Declaração Prévia de Serviços) conforme
    o schema do Portal Nacional NFS-e (http://www.sped.fazenda.gov.br/nfse).

    tomador: dict com chaves — razao_social, cnpj (ou cpf), endereco (opcional), email (opcional)
    valor: float — valor bruto do serviço (sem impostos)
    descricao: str — descrição do serviço
    ano, mes: int — competência

    Retorna (lxml.etree._Element, inf_id).
    """
    from lxml import etree

    NS       = "http://www.sped.fazenda.gov.br/nfse"
    cfg_nfse = cfg["nfse"]
    emitente = cfg["emitente"]

    cnpj_prest    = re.sub(r"\D", "", emitente["cnpj"])
    cpf_cnpj_toma = re.sub(r"\D", "", tomador.get("cnpj") or tomador.get("cpf") or "")
    agora  = datetime.datetime.now()
    dhEmi  = agora.strftime("%Y-%m-%dT%H:%M:%S") + "-03:00"
    n_dps  = _proximo_n_dps()

    # TSIdDPS: "DPS" + cMun(7) + tpInsc(1) + nInsc(14) + serie(5) + nDPS(15) = 45 chars
    c_mun   = str(cfg_nfse["codigo_municipio"]).zfill(7)
    tp_insc = "2" if len(cnpj_prest) == 14 else "1"
    inf_id  = f"DPS{c_mun}{tp_insc}{cnpj_prest}11111{str(n_dps).zfill(15)}"

    # cTribNac: 6 dígitos — item(2) + subitem(2) + desdobro(2) — ex: "13.03.01" → "130301"
    partes_srv  = cfg_nfse["codigo_servico"].split(".")
    item        = partes_srv[0].strip().zfill(2) if len(partes_srv) > 0 else "00"
    subitem     = partes_srv[1].strip().zfill(2) if len(partes_srv) > 1 else "00"
    desdobro    = partes_srv[2].strip().zfill(2) if len(partes_srv) > 2 else "00"
    cod_trib    = item + subitem + desdobro

    aliq_iss = float(cfg_nfse.get("aliquota_iss", 3.0))

    def el(parent, tag, text=None):
        e = etree.SubElement(parent, f"{{{NS}}}{tag}")
        if text is not None:
            e.text = str(text)
        return e

    # ── Raiz ──────────────────────────────────────────────────────────────────
    dps = etree.Element(f"{{{NS}}}DPS", nsmap={None: NS})
    dps.set("versao", "1.00")
    inf = etree.SubElement(dps, f"{{{NS}}}infDPS")
    inf.set("Id", inf_id)

    # ── Cabeçalho ─────────────────────────────────────────────────────────────
    el(inf, "tpAmb",    "1" if cfg_nfse["ambiente"] == "producao" else "2")
    el(inf, "dhEmi",    dhEmi)
    el(inf, "verAplic", "1.00")
    el(inf, "serie",    "11111")
    el(inf, "nDPS",     str(n_dps).zfill(15))
    el(inf, "dCompet",  f"{ano}-{mes:02d}-01")
    el(inf, "tpEmit",   "1")   # 1 = Prestador
    el(inf, "cLocEmi",  str(cfg_nfse["codigo_municipio"]))

    # ── Prestador ─────────────────────────────────────────────────────────────
    prest = el(inf, "prest")
    el(prest, "CNPJ" if len(cnpj_prest) == 14 else "CPF", cnpj_prest)
    im = cfg_nfse.get("im", "")
    if im:
        el(prest, "IM", str(im))
    fone_emit = re.sub(r"\D", "", emitente.get("telefone", ""))
    if fone_emit:
        el(prest, "fone", fone_emit)
    email_emit = emitente.get("email", "")
    if email_emit:
        el(prest, "email", email_emit)
    reg = el(prest, "regTrib")
    op_sn = cfg_nfse.get("op_simples_nacional", "3")  # 1=Não optante 2=MEI 3=ME/EPP
    el(reg, "opSimpNac", op_sn)
    if op_sn == "3":
        el(reg, "regApTribSN", cfg_nfse.get("reg_ap_trib_sn", "1"))
    el(reg, "regEspTrib", cfg_nfse.get("reg_esp_trib", "0"))

    # ── Tomador ───────────────────────────────────────────────────────────────
    if cpf_cnpj_toma:
        toma = el(inf, "toma")
        el(toma, "CNPJ" if len(cpf_cnpj_toma) == 14 else "CPF", cpf_cnpj_toma)
        el(toma, "xNome", tomador["razao_social"][:150])
        end_c = tomador.get("endereco") or {}
        if end_c.get("logradouro") and end_c.get("numero") and end_c.get("bairro"):
            end_el  = el(toma, "end")
            cep     = re.sub(r"\D", "", end_c.get("cep") or "")
            c_mun_t = re.sub(r"\D", "", str(end_c.get("codigo_municipio") or cfg_nfse["codigo_municipio"]))
            if c_mun_t or cep:
                end_nac = el(end_el, "endNac")
                el(end_nac, "cMun", c_mun_t or str(cfg_nfse["codigo_municipio"]))
                if cep:
                    el(end_nac, "CEP", cep)
            el(end_el, "xLgr",    end_c["logradouro"][:125])
            el(end_el, "nro",     end_c["numero"][:10])
            if end_c.get("complemento"):
                el(end_el, "xCpl", end_c["complemento"][:60])
            el(end_el, "xBairro", end_c["bairro"][:72])
        if tomador.get("email"):
            el(toma, "email", tomador["email"][:80])

    # ── Serviço ───────────────────────────────────────────────────────────────
    serv      = el(inf, "serv")
    loc_prest = el(serv, "locPrest")
    el(loc_prest, "cLocPrestacao", str(cfg_nfse["codigo_municipio"]))
    cserv = el(serv, "cServ")
    el(cserv, "cTribNac",  cod_trib)
    el(cserv, "xDescServ", descricao[:2000])
    nbs = cfg_nfse.get("nbs", "")
    if nbs:
        el(cserv, "cNBS", str(nbs))

    # ── Valores ───────────────────────────────────────────────────────────────
    valores  = el(inf, "valores")
    v_serv   = el(valores, "vServPrest")
    el(v_serv, "vServ", f"{valor:.2f}")

    trib     = el(valores, "trib")
    trib_mun = el(trib, "tribMun")
    el(trib_mun, "tribISSQN",  "1")   # 1 = Operação tributável
    el(trib_mun, "tpRetISSQN", "1")   # 1 = Não retido

    trib_fed     = el(trib, "tribFed")
    piscofins_el = el(trib_fed, "piscofins")
    el(piscofins_el, "vPis",    "0.00")
    el(piscofins_el, "vCofins", "0.00")

    tot      = el(trib, "totTrib")
    aliq_sn  = float(cfg_nfse.get("aliquota_simples_nacional", 0))
    if op_sn == "3" and aliq_sn:
        aliq_fed = round(max(0.0, aliq_sn - aliq_iss), 2)
        pt = el(tot, "pTotTrib")
        el(pt, "pTotTribFed", f"{aliq_fed:.2f}")
        el(pt, "pTotTribEst", "0.00")
        el(pt, "pTotTribMun", f"{aliq_iss:.2f}")
    else:
        el(tot, "indTotTrib", "0")

    return dps, inf_id


# ──────────────────────────────────────────────
# ASSINATURA XMLDSig
# ──────────────────────────────────────────────

def _assinar_dps(dps_elem, crt_path, key_path, inf_id):
    """Assina o DPS com XMLDSig envelopado usando xmlsec (libxmlsec1)."""
    import xmlsec

    NS_DPS = "http://www.sped.fazenda.gov.br/nfse"
    inf    = dps_elem.find(f"{{{NS_DPS}}}infDPS")

    sign = xmlsec.template.create(dps_elem, xmlsec.Transform.C14N, xmlsec.Transform.RSA_SHA256)
    dps_elem.append(sign)

    ref = xmlsec.template.add_reference(sign, xmlsec.Transform.SHA256, uri=f"#{inf_id}")
    xmlsec.template.add_transform(ref, xmlsec.Transform.ENVELOPED)

    ki = xmlsec.template.ensure_key_info(sign)
    xmlsec.template.add_x509_data(ki)

    ctx = xmlsec.SignatureContext()
    key = xmlsec.Key.from_file(key_path, xmlsec.KeyFormat.PEM, None)
    key.load_cert_from_file(crt_path, xmlsec.KeyFormat.CERT_PEM)
    ctx.key = key
    ctx.register_id(inf, "Id")
    ctx.sign(sign)

    return dps_elem


# ──────────────────────────────────────────────
# EMISSÃO
# ──────────────────────────────────────────────

def emitir_nfse(cfg, tomador, valor, descricao, ano, mes, saida_dir=None):
    """
    Emite NFS-e via API do Portal Nacional (sefin.nfse.gov.br).

    Autenticação: mTLS com e-CNPJ (.pfx) — sem OAuth.
    Fluxo: DPS XML → assina → gzip → base64 → POST /nfse
    Retorna o caminho do DANFSe (PDF) ou None em falha.

    Parâmetros:
        cfg       — dict carregado de config/config.json
        tomador   — dict: razao_social, cnpj (ou cpf), endereco (opcional), email (opcional)
        valor     — float: valor bruto do serviço
        descricao — str: descrição do serviço (até 2000 chars)
        ano, mes  — int: competência
        saida_dir — Path opcional para salvar XML e PDF (padrão: ./saida)
    """
    from lxml import etree

    saida = Path(saida_dir) if saida_dir else SAIDA_DIR
    saida.mkdir(exist_ok=True)

    cfg_cert = cfg["certificado"]
    cfg_nfse = cfg["nfse"]

    pfx_path  = BASE_DIR / cfg_cert["pfx_path"]
    pfx_senha = cfg_cert.get("pfx_senha") or input("Senha do certificado .pfx: ").strip()

    producao = cfg_nfse["ambiente"] == "producao"
    base_url = (
        "https://sefin.nfse.gov.br/SefinNacional"
        if producao
        else "https://sefin.producaorestrita.nfse.gov.br/sefinnacional"
    )

    crt_tmp = key_tmp = None
    try:
        print("[NFS-e] Extraindo certificados mTLS...")
        crt_tmp, key_tmp = extrair_certs_pfx(pfx_path, pfx_senha)

        print("[NFS-e] Construindo DPS XML...")
        dps_elem, inf_id = _build_dps_xml(cfg, tomador, valor, descricao, ano, mes)

        print("[NFS-e] Assinando XML...")
        signed_elem = _assinar_dps(dps_elem, crt_tmp, key_tmp, inf_id)

        xml_bytes = etree.tostring(signed_elem, xml_declaration=True, encoding="UTF-8")
        xml_b64   = base64.b64encode(gzip.compress(xml_bytes)).decode()

        url = f"{base_url}/nfse"
        print(f"[NFS-e] Enviando DPS → {url}")
        resp = requests.post(
            url,
            json={"dpsXmlGZipB64": xml_b64},
            headers={"Content-Type": "application/json"},
            cert=(crt_tmp, key_tmp),
            verify=_verify_ssl_bundle(),
            timeout=60,
        )

        if resp.status_code not in (200, 201, 202):
            print(f"[NFS-e] ERRO {resp.status_code}: {resp.text[:2000]}")
            print("[NFS-e] Emita manualmente em https://www.nfse.gov.br")
            return None

        dados  = resp.json()
        chave  = (
            dados.get("chaveAcesso")
            or dados.get("nfse", {}).get("chaveAcesso")
            or dados.get("nfse", {}).get("chave")
            or ""
        )
        numero = str(dados.get("numero") or dados.get("nfse", {}).get("numero") or "").strip()
        print(f"[NFS-e] Emitida! Chave: {chave}" + (f" | Número: {numero}" if numero else ""))

        caminho_pdf = None
        if chave:
            nome_base = f"nfse_{ano}{mes:02d}_{re.sub(r'\\W', '_', tomador['razao_social'])[:40]}"

            # XML
            try:
                xml_resp = requests.get(
                    f"{base_url}/nfse/{chave}",
                    cert=(crt_tmp, key_tmp),
                    verify=_verify_ssl_bundle(),
                    timeout=30,
                )
                if xml_resp.status_code == 200:
                    try:
                        d = xml_resp.json()
                        raw = d.get("nfseXmlGZipB64") or d.get("xmlNfse") or d.get("nfseXml") or ""
                        xml_content = gzip.decompress(base64.b64decode(raw)) if raw else xml_resp.content
                    except Exception:
                        xml_content = xml_resp.content
                    caminho_xml = saida / f"{nome_base}.xml"
                    caminho_xml.write_bytes(xml_content)
                    print(f"[NFS-e] XML salvo: {caminho_xml}")
            except Exception as e:
                print(f"[NFS-e] Aviso: não foi possível baixar o XML: {e}")

            # DANFSe (PDF)
            pdf_resp = requests.get(
                f"{base_url}/danfse/{chave}",
                cert=(crt_tmp, key_tmp),
                verify=_verify_ssl_bundle(),
                timeout=30,
            )
            if pdf_resp.status_code == 200:
                caminho_pdf = saida / f"{nome_base}.pdf"
                caminho_pdf.write_bytes(pdf_resp.content)
                print(f"[NFS-e] DANFSe salvo: {caminho_pdf}")
            else:
                print(f"[NFS-e] PDF indisponível via API (HTTP {pdf_resp.status_code}).")
                print(f"        Acesse manualmente: {base_url}/danfse/{chave}")

        return caminho_pdf

    except Exception as e:
        texto = str(e).lower()
        if any(x in texto for x in ("failed to resolve", "name or service not known",
                                    "getaddrinfo failed", "nodename nor servname")):
            print("[NFS-e] Sem acesso ao servidor (DNS/rede). Verifique sua conexão.")
        elif isinstance(e, requests.exceptions.RequestException):
            print(f"[NFS-e] Erro de rede: {e}")
        else:
            print(f"[NFS-e] Erro: {e}")
            import traceback
            traceback.print_exc()
        print("[NFS-e] Emita manualmente em https://www.nfse.gov.br")
        return None

    finally:
        _unlink_temp(crt_tmp)
        _unlink_temp(key_tmp)


# ──────────────────────────────────────────────
# CLI
# ──────────────────────────────────────────────

def _input(prompt, padrao=None):
    sufixo = f" [{padrao}]" if padrao is not None else ""
    val = input(f"{prompt}{sufixo}: ").strip()
    return val if val else padrao


def main():
    parser = argparse.ArgumentParser(
        description="Emite NFS-e via API do Portal Nacional (nfse.gov.br)"
    )
    parser.add_argument("--tomador",    help="Razão social do tomador")
    parser.add_argument("--cnpj",       help="CNPJ ou CPF do tomador (somente números)")
    parser.add_argument("--valor",      type=float, help="Valor bruto do serviço (R$)")
    parser.add_argument("--descricao",  help="Descrição do serviço")
    parser.add_argument("--ano",        type=int,   help="Ano de competência")
    parser.add_argument("--mes",        type=int,   help="Mês de competência (1-12)")
    parser.add_argument("--config",     default=str(CONFIG_PATH), help="Caminho do config.json")
    parser.add_argument("--saida",      default=str(SAIDA_DIR),   help="Diretório de saída")
    args = parser.parse_args()

    cfg = carregar_config() if args.config == str(CONFIG_PATH) else json.loads(Path(args.config).read_text())

    hoje    = datetime.date.today()
    mes_ref = hoje.month - 1 if hoje.month > 1 else 12
    ano_ref = hoje.year    if hoje.month > 1 else hoje.year - 1

    tomador_nome = args.tomador  or _input("Razão social do tomador")
    tomador_doc  = args.cnpj     or _input("CNPJ ou CPF do tomador (só números)")
    valor        = args.valor    or float((_input("Valor do serviço (R$)") or "0").replace(",", "."))
    descricao    = args.descricao or _input("Descrição do serviço")
    ano          = args.ano      or int(_input("Ano de competência",  str(ano_ref)))
    mes          = args.mes      or int(_input("Mês de competência",  str(mes_ref)))

    doc_limpo = re.sub(r"\D", "", tomador_doc)
    tomador = {
        "razao_social": tomador_nome,
        "cnpj": doc_limpo if len(doc_limpo) == 14 else "",
        "cpf":  doc_limpo if len(doc_limpo) == 11 else "",
    }

    resultado = emitir_nfse(cfg, tomador, valor, descricao, ano, mes, saida_dir=args.saida)

    if resultado:
        print(f"\nConcluído: {resultado}")
    else:
        print("\nNFS-e não pôde ser emitida via API. Verifique os logs acima.")
        sys.exit(1)


if __name__ == "__main__":
    main()
