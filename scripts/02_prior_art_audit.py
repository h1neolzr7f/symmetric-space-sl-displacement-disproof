#!/usr/bin/env python3
"""Stage 2: Primary-Source Academic & Platform Prior-Art Audit for mo-460923.

Audits 5 authoritative primary sources:
1. Left to Solve upstream Git tree (statements/mo-460923.lean vs proofs/mo-460923.lean)
2. Left to Solve live /api/pending earliest-PR check
3. Zenodo REST API (existing preprints / DOIs)
4. arXiv Atom API (math.DG / math.GR preprints)
5. OpenAlex, StackExchange (MO 460923), & Crossref Scholarly APIs (BibTeX DOI verification)
"""
import argparse
from datetime import datetime, timezone
import gzip
import json
import os
import subprocess
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET


def http_get(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "litang-academic-publish/1.0 (https://github.com/h1neolzr7f)",
            "Accept-Encoding": "gzip",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as r:
        raw = r.read()
        if r.headers.get("Content-Encoding", "").lower() == "gzip":
            raw = gzip.decompress(raw)
        return raw.decode("utf-8", errors="replace")


def audit_lefttosolve(pid: str, bare_dir: str, base_sha: str) -> dict:
    has_stmt = None
    has_proof = None
    if bare_dir and os.path.isdir(bare_dir):
        has_stmt = bool(subprocess.run(
            ["git", "--git-dir", bare_dir, "ls-tree", base_sha, f"statements/{pid}.lean"],
            capture_output=True, text=True, timeout=15,
        ).stdout.strip())
        has_proof = bool(subprocess.run(
            ["git", "--git-dir", bare_dir, "ls-tree", base_sha, f"proofs/{pid}.lean"],
            capture_output=True, text=True, timeout=15,
        ).stdout.strip())
    pending = {}
    try:
        u = f"https://lefttosolve.com/api/pending?view=earliest&paths=proofs/{pid}.lean&by=h1neolzr7f"
        pending = json.loads(http_get(u, timeout=15))
    except Exception as e:
        pending = {"error": str(e)}
    return {
        "upstream_commit_checked": base_sha,
        "statement_exists_on_main": has_stmt,
        "proof_merged_on_main": has_proof,
        "competing_pending_prs": pending.get("earliest", {}),
        "pending_as_of": pending.get("asOf"),
    }


def audit_mathoverflow(qid: int) -> dict:
    try:
        q_url = f"https://api.stackexchange.com/2.3/questions/{qid}?site=mathoverflow"
        c_url = f"https://api.stackexchange.com/2.3/questions/{qid}/comments?site=mathoverflow"
        q_data = json.loads(http_get(q_url, timeout=15))
        c_data = json.loads(http_get(c_url, timeout=15))
        item = (q_data.get("items") or [{}])[0]
        created = item.get("creation_date")
        edited = item.get("last_edit_date")
        return {
            "question_id": qid,
            "title": item.get("title"),
            "author": (item.get("owner") or {}).get("display_name"),
            "created_utc": datetime.fromtimestamp(created, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ") if created else None,
            "edited_utc": datetime.fromtimestamp(edited, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ") if edited else None,
            "is_answered": item.get("is_answered"),
            "answer_count": item.get("answer_count"),
            "comment_count": len(c_data.get("items") or []),
            "comment_authors": sorted({(c.get("owner") or {}).get("display_name", "") for c in (c_data.get("items") or [])}),
            "link": item.get("link"),
        }
    except Exception as e:
        return {"question_id": qid, "error": str(e)}


def audit_zenodo(queries: list[str]) -> list[dict]:
    hits = []
    for q in queries:
        try:
            url = f"https://zenodo.org/api/records?q={urllib.parse.quote(q)}&size=8"
            data = json.loads(http_get(url, timeout=20))
            for rec in data.get("hits", {}).get("hits", []):
                md = rec.get("metadata", {})
                hits.append({
                    "query": q,
                    "doi": rec.get("doi"),
                    "title": md.get("title"),
                    "publication_date": md.get("publication_date"),
                    "creators": [c.get("name") for c in md.get("creators", [])[:4]],
                })
        except Exception as e:
            hits.append({"query": q, "error": str(e)})
    return hits


def audit_arxiv(queries: list[str]) -> list[dict]:
    hits = []
    ns = {"a": "http://www.w3.org/2005/Atom"}
    for q in queries:
        try:
            url = f"https://export.arxiv.org/api/query?search_query={urllib.parse.quote(q)}&max_results=6"
            root = ET.fromstring(http_get(url, timeout=20))
            for entry in root.findall("a:entry", ns):
                hits.append({
                    "query": q,
                    "id": (entry.findtext("a:id", "", ns) or "").strip(),
                    "title": " ".join((entry.findtext("a:title", "", ns) or "").split()),
                    "published": (entry.findtext("a:published", "", ns) or "")[:10],
                    "authors": [(au.findtext("a:name", "", ns) or "") for au in entry.findall("a:author", ns)[:5]],
                })
        except Exception as e:
            hits.append({"query": q, "error": str(e)})
    return hits


def audit_openalex(query: str) -> list[dict]:
    hits = []
    try:
        url = f"https://api.openalex.org/works?search={urllib.parse.quote(query)}&per-page=6&mailto=dinglitangking@gmail.com"
        data = json.loads(http_get(url, timeout=20))
        for w in data.get("results", []):
            hits.append({
                "title": w.get("title"),
                "year": w.get("publication_year"),
                "doi": w.get("doi"),
                "authors": [a.get("author", {}).get("display_name") for a in w.get("authorships", [])[:5]],
            })
    except Exception as e:
        hits.append({"error": str(e)})
    return hits


def verify_crossref_dois(dois: list[str]) -> list[dict]:
    verified = []
    for doi in dois:
        time.sleep(0.30)
        try:
            url = f"https://api.crossref.org/works/{urllib.parse.quote(doi)}"
            msg = json.loads(http_get(url, timeout=20))["message"]
            verified.append({
                "doi": doi,
                "status": "VERIFIED",
                "title": (msg.get("title") or [""])[0],
                "container": (msg.get("container-title") or [msg.get("publisher", "")])[0],
                "volume": msg.get("volume"),
                "issue": msg.get("issue"),
                "page": msg.get("page"),
                "year": (msg.get("published", {}).get("date-parts") or [[None]])[0][0],
            })
        except Exception as e:
            verified.append({"doi": doi, "status": "ERROR", "error": str(e)})
    return verified


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem-id", default="mo-460923")
    ap.add_argument("--out", default="reports/prior_art_report.json")
    ap.add_argument("--bare-dir", default=os.environ.get("OMA_BARE_DIR", ""))
    ap.add_argument("--base-sha", default="29f946d4efcaf4e1e9ed52160fa9005c7bcde8b3")
    args = ap.parse_args()

    dois_to_verify = [
        "10.1007/978-3-662-12494-9",
        "10.1090/gsm/034",
        "10.1515/9781400827787",
        "10.1007/978-1-4612-0653-8",
        "10.1073/pnas.35.7.408",
        "10.1007/978-1-4612-0541-8",
        "10.1007/978-3-030-79876-5_37",
        "10.1145/3372885.3373824",
    ]

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": args.problem_id,
        "lefttosolve_primary_audit": audit_lefttosolve(args.problem_id, args.bare_dir, args.base_sha),
        "mathoverflow_primary_audit": audit_mathoverflow(460923),
        "zenodo_records": audit_zenodo([
            '"symmetric space" "SL(d" "Lean"',
            "mo-460923",
        ]),
        "arxiv_preprints": audit_arxiv([
            'all:"symmetric space" AND all:"displacement" AND all:"Lean"',
            'all:"SL(n,R)/SO(n)" AND all:"translation length"',
        ]),
        "openalex_works": audit_openalex("symmetric space SL(n,R)/SO(n) displacement function translation length"),
        "crossref_bibtex_verification": verify_crossref_dois(dois_to_verify),
    }
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
