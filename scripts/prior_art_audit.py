#!/usr/bin/env python3
"""Stage 2 Primary-Source Prior-Art Audit for VeriRoute-SQ8.

Queries arXiv Atom API, Zenodo REST API, and OpenAlex API directly to record
primary-source prior art across Lean 4 formal verification of dynamic graph ANN,
overlapping block-FWHT SQ8 quantization, and MERIT/RP-Tuning.
"""
from __future__ import annotations

import datetime
import json
import os
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_PATH = os.path.join(REPO_ROOT, "reports", "prior_art_report.json")


def fetch(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "VeriRouteSQ8-PriorArtAudit/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="replace")


def query_arxiv(search_query: str, max_results: int = 5) -> list[dict]:
    url = (
        "https://export.arxiv.org/api/query?search_query="
        + urllib.parse.quote(search_query)
        + f"&start=0&max_results={max_results}"
    )
    try:
        xml_txt = fetch(url)
        ns = {"a": "http://www.w3.org/2005/Atom"}
        root = ET.fromstring(xml_txt)
        out = []
        for e in root.findall("a:entry", ns):
            out.append({
                "id": (e.findtext("a:id", "", ns) or "").strip(),
                "title": " ".join((e.findtext("a:title", "", ns) or "").split()),
                "published": (e.findtext("a:published", "", ns) or "").strip(),
            })
        return out
    except Exception as exc:
        return [{"error": str(exc)}]


def query_zenodo(q: str, size: int = 5) -> dict:
    url = "https://zenodo.org/api/records?q=" + urllib.parse.quote(q) + f"&size={size}"
    try:
        data = json.loads(fetch(url))
        hits = data.get("hits", {})
        return {
            "total": hits.get("total", 0),
            "top_titles": [h.get("metadata", {}).get("title", "") for h in hits.get("hits", [])[:size]],
        }
    except Exception as exc:
        return {"error": str(exc)}


def query_openalex(q: str, per_page: int = 5) -> dict:
    url = "https://api.openalex.org/works?search=" + urllib.parse.quote(q) + f"&per-page={per_page}"
    try:
        data = json.loads(fetch(url))
        return {
            "count": data.get("meta", {}).get("count", 0),
            "top_titles": [w.get("title", "") for w in data.get("results", [])[:per_page]],
        }
    except Exception as exc:
        return {"error": str(exc)}


def main() -> None:
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "arxiv_queries": {
            "lean4_dynamic_ann_graph": query_arxiv('all:"Lean 4" AND all:"nearest neighbor" AND all:"graph"'),
            "block_fwht_sq8_hnsw": query_arxiv('all:"Hadamard" AND all:"scalar quantization" AND all:"nearest neighbor"'),
            "crouting_2509_00365": query_arxiv("id:2509.00365"),
            "rp_tuning_2602_08097": query_arxiv("id:2602.08097"),
        },
        "zenodo_queries": {
            "lean4_dynamic_graph_ann": query_zenodo('"Lean 4" "approximate nearest neighbor"'),
            "veriroute_sq8": query_zenodo('"VeriRoute-SQ8"'),
        },
        "openalex_queries": {
            "lean4_vector_search_formal_verification": query_openalex("Lean 4 approximate nearest neighbor graph formal verification"),
        },
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
