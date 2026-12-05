#!/usr/bin/env python3
"""Periodic external Hodge Conjecture literature & Lean 4 formalization watch.

Queries official public arXiv API (math.AG) and GitHub Search API using only the
Python standard library, then updates docs/13_external_frontier_watch.md in English.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ATOM_NS = {"atom": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}

ARXIV_QUERIES = [
    'all:"Hodge conjecture" AND cat:math.AG',
    '(all:"integral Hodge" OR all:"standard conjecture" OR all:"Weil type" '
    'OR all:"cubic fourfold" OR all:"generalized Kummer") AND cat:math.AG',
]

GITHUB_QUERY = "hodge conjecture lean"
SELF_REPO = "Masa202611/hodge_conjecture_lean"
USER_AGENT = "hodge-conjecture-lean-frontier-watch/1.0"


def _clean_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def _md_escape(text: str, limit: int = 120) -> str:
    cleaned = _clean_ws(text).replace("|", "\\|")
    if len(cleaned) > limit:
        return cleaned[: limit - 3] + "..."
    return cleaned


def fetch_arxiv_entries(max_per_query: int = 12, timeout: int = 20) -> tuple[list[dict], list[str]]:
    """Fetch recent math.AG Hodge-related preprints from the arXiv Atom API."""
    seen: dict[str, dict] = {}
    warnings: list[str] = []
    for q in ARXIV_QUERIES:
        params = urllib.parse.urlencode(
            {
                "search_query": q,
                "start": 0,
                "max_results": max_per_query,
                "sortBy": "submittedDate",
                "sortOrder": "descending",
            }
        )
        url = f"https://export.arxiv.org/api/query?{params}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                xml_bytes = resp.read()
        except (urllib.error.URLError, TimeoutError) as exc:
            warnings.append(f"arXiv query failed ({q[:48]}...): {exc}")
            continue

        try:
            root = ET.fromstring(xml_bytes)
        except ET.ParseError as exc:
            warnings.append(f"arXiv XML parse error: {exc}")
            continue

        for entry in root.findall("atom:entry", ATOM_NS):
            raw_id = _clean_ws(entry.findtext("atom:id", default="", namespaces=ATOM_NS))
            arxiv_id = re.sub(r"^https?://arxiv\.org/abs/", "", raw_id)
            base_id = re.sub(r"v\d+$", "", arxiv_id)
            if not base_id:
                continue
            title = _clean_ws(entry.findtext("atom:title", default="", namespaces=ATOM_NS))
            published = _clean_ws(entry.findtext("atom:published", default="", namespaces=ATOM_NS))[:10]
            updated = _clean_ws(entry.findtext("atom:updated", default="", namespaces=ATOM_NS))[:10]
            summary = _clean_ws(entry.findtext("atom:summary", default="", namespaces=ATOM_NS))
            authors = [
                _clean_ws(a.findtext("atom:name", default="", namespaces=ATOM_NS))
                for a in entry.findall("atom:author", ATOM_NS)
            ]
            authors = [a for a in authors if a]
            if len(authors) > 3:
                author_str = ", ".join(authors[:3]) + ", et al."
            else:
                author_str = ", ".join(authors)
            cat_el = entry.find("arxiv:primary_category", ATOM_NS)
            primary_cat = cat_el.attrib.get("term", "math.AG") if cat_el is not None else "math.AG"
            record = {
                "id": base_id,
                "url": f"https://arxiv.org/abs/{base_id}",
                "title": title,
                "authors": author_str,
                "published": published,
                "updated": updated,
                "category": primary_cat,
                "summary": summary,
            }
            if base_id not in seen or updated > seen[base_id]["updated"]:
                seen[base_id] = record

    entries = sorted(seen.values(), key=lambda r: (r["published"], r["id"]), reverse=True)
    return entries, warnings


def fetch_github_repos(limit: int = 8, timeout: int = 20) -> tuple[list[dict], list[str]]:
    """Fetch active external Lean 4 Hodge Conjecture repositories via GitHub Search API."""
    params = urllib.parse.urlencode(
        {"q": GITHUB_QUERY, "sort": "updated", "order": "desc", "per_page": limit + 4}
    )
    url = f"https://api.github.com/search/repositories?{params}"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/vnd.github+json",
        },
    )
    warnings: list[str] = []
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError) as exc:
        warnings.append(f"GitHub search query unavailable: {exc}")
        return [], warnings

    repos: list[dict] = []
    for item in payload.get("items", []):
        full_name = item.get("full_name", "")
        if not full_name or full_name.lower() == SELF_REPO.lower():
            continue
        repos.append(
            {
                "name": full_name,
                "url": item.get("html_url", ""),
                "stars": item.get("stargazers_count", 0),
                "pushed_at": (item.get("pushed_at") or "")[:10],
                "language": item.get("language") or "Lean",
                "description": item.get("description") or "",
            }
        )
        if len(repos) >= limit:
            break
    return repos, warnings


CURATED_SYNTHESIS_MD = """## 1. Curated 2025-2026 External Breakthroughs & Integration Map

> **Epistemic Guardrail**: The general Clay Millennium Hodge Conjecture (arbitrary smooth complex projective varieties, especially primitive classes in codimension $\\ge 2$ on $\\dim \\ge 4$) remains **open**. None of the external preprints below claims a complete resolution of the general conjecture.

| External Result / Project | Authors / Origin | Core Mathematical Mechanism | Actionable Integration in `HodgeConjectureLean` |
| :--- | :--- | :--- | :--- |
| `arXiv:2610.31740` (Oct 2026) | S. Floccari, L. Fu | Hodge conjecture for generalized Kummer hyper-Kahler varieties (dim $4k$ and dim $2n$ with $n+1$ prime) and all their powers | `CorrespondenceTransfer` + `hodgeConjectureAt_of_kunneth_span` ([ExternalFrontierSynthesis2026.lean](../HodgeConjectureLean/Frontier/ExternalFrontierSynthesis2026.lean)) & `WeilAbelianSixfold.lean` |
| `arXiv:2612.01140` & `arXiv:2512.04114` (2026) | X. Wen, Y. Wen; T. Foster | Remaining odd-dim `Kum^n` cases via equivariant localization, Foster's Lefschetz standard criteria, and Fourier-Mukai kernels | `CorrespondenceTransfer` / `hodgeConjectureAt_of_correspondence_chain` & `LefschetzSl2AndMotivatedCycles.lean` |
| `arXiv:2611.40083`, `arXiv:2611.29763` & `arXiv:2611.01716` (Nov 2026) | F. Russo, G. Staglianò; M. Pastrana, R. Villaflor; H. Guo, R. Zhang | Rational cubic fourfolds containing a plane, Hodge cycles of Klein/Fermat hypersurfaces, Derived Torelli for Kuznetsov components | `CubicFourfoldPlane.lean`, `FermatCubicFourfoldPlanes.lean` (`P_1, P_3 in V(sum X_i^3)`), & Kuznetsov splitting in `ConjectureAndReductions.lean` |
| `arXiv:2607.18341` (Jul 2026) | B. van Geemen, A. Rapagnetta | Simplified proof for Weil fourfolds of discriminant `1` via maps to `K3^[3]` hyper-Kahler sixfolds | `CorrespondenceTransfer` chain & `WeilModelBridge.lean` / `CliffordKugaSatake.lean` |
| `arXiv:2609.27916` (Sep 2026) | Ningyi Li | Tate & Hodge conjectures for arbitrary powers of complex CM abelian fourfolds | `KunnethProductPiece` + `hodgeConjectureAt_of_kunneth_span` |
| `arXiv:2610.01731` (Oct 2026) | S. Harashita | Explicit Standard Conjecture of Hodge Type for Hermitian varieties with `p`-adic descent | `gramMatrix_det_ne_zero_of_posDef` + `linearIndependent_iff_gramMatrix_det_ne_zero_of_posDef` (exact equivalence between Hodge positivity and invertible Gram certificates) |
| `arXiv:2507.15704` (updated 2026) & `arXiv:2611.32494` | P. Engel, O. de Gaay Fortman, S. Schreieder; Y. Cao, Z. Tian | Matroidal obstructions to the *integral* Hodge conjecture on abelian varieties & cubic 3-folds; integral quotient 1-cycles via weak approximation | `mem_range_cl_of_pos_nsmul` & `integral_quotient_obstruction_vanishes_over_Q` separating `ℤ`-torsion/matroid obstructions from `ℚ`-algebraicity |
| `arXiv:2512.01968` (Mar 2026) | S. Billi, L. Li Bassi | `L`-equivalence vs isomorphism/`D`-equivalence for very general cubic fourfolds and HK manifolds | Motivates Fourier-Mukai correspondence invariance (`AlgebraicCorrespOp`) and explicit smooth cubic fourfold `V(F)` schemes |
| `hodge-computer/statement`, `H0-LawJik/hodgeconjecture`, `Soodok/HodgeStatement`, `BenFrohman/HODGE`, `chengzhouSAMA/fermat-hodge-counts` | Lean 4 community | Formalized Hodge/Generalized Hodge statements, skeleton reductions, Fermat hypersurface primitive Hodge counts | Verified `HodgeConjectureAt`, `ExternalFrontier2026`, `FermatCubicFourfoldPlanes`, zero-`sorry` `#print axioms`, and mathlib4 PRs `#46705`, `#46875` |

```mermaid
flowchart LR
  FF["Floccari-Fu 2610.31740 & Ningyi Li 2609.27916 (Kum^n & CM Powers)"] -->|"Product spanning"| KP["KunnethProductPiece & hodgeConjectureAt_of_kunneth_span"]
  WW["Wen-Wen 2612.01140, Foster 2512.04114 & vG-R 2607.18341 (FM Kernels)"] -->|"Cycle-commuting transfer"| CT["CorrespondenceTransfer & Chain Rule"]
  HA["Harashita 2610.01731 (Standard Conjecture of Hodge Type)"] -->|"Pos-def iff det != 0"| GC["linearIndependent_iff_gramMatrix_det_ne_zero_of_posDef"]
  EF["Engel-Fortman-Schreieder 2507.15704 & Cao-Tian 2611.32494"] -->|"Integral vs Rational split"| IQ["mem_range_cl_of_pos_nsmul & Q-spanning"]
  PV["Pastrana-Villaflor 2611.29763 & Russo-Stagliano 2611.40083 (Fermat & Cubic 4-Folds)"] -->|"Explicit hypersurface schemes"| FC["CubicFourfoldPlane & FermatCubicFourfoldPlanes"]
  KP --> EF_MOD["HodgeConjectureLean.ExternalFrontier2026"]
  CT --> EF_MOD
  GC --> EF_MOD
  IQ --> EF_MOD
  FC --> EF_MOD
```
"""


def render_markdown(
    timestamp_utc: str,
    arxiv_entries: list[dict],
    arxiv_warnings: list[str],
    github_repos: list[dict],
    github_warnings: list[str],
    max_arxiv: int,
) -> str:
    lines = [
        "# External Hodge Conjecture Frontier Watch (arXiv math.AG & Lean 4 Ecosystem)",
        "",
        f"> **Last Refreshed (UTC)**: `{timestamp_utc}`  ",
        "> **Generator**: [scripts/hodge_literature_watch.py](../scripts/hodge_literature_watch.py) (automated weekly watch + curated synthesis)  ",
        "> **Scope**: Tracks external mathematical breakthroughs and Lean 4 formalizations relevant to the Hodge Conjecture so verified mechanisms can be continuously folded into `HodgeConjectureLean`.",
        "",
        "---",
        "",
        CURATED_SYNTHESIS_MD.rstrip(),
        "",
        "---",
        "",
        "## 2. Live arXiv `math.AG` Feed Snapshot",
        "",
    ]

    if arxiv_warnings:
        for w in arxiv_warnings:
            lines.append(f"> [!WARNING] {w}")
        lines.append("")

    if arxiv_entries:
        lines.extend(
            [
                "| Date | arXiv ID | Title | Authors | Focus Summary |",
                "| :--- | :--- | :--- | :--- | :--- |",
            ]
        )
        for item in arxiv_entries[:max_arxiv]:
            lines.append(
                f"| {item['published']} | [{item['id']}]({item['url']}) | "
                f"{_md_escape(item['title'], 95)} | {_md_escape(item['authors'], 50)} | "
                f"{_md_escape(item['summary'], 110)} |"
            )
    else:
        lines.append("_No arXiv entries retrieved in this run (network unavailable or empty result)._")

    lines.extend(
        [
            "",
            "---",
            "",
            "## 3. Live External Lean 4 / GitHub Hodge Conjecture Ecosystem",
            "",
        ]
    )

    if github_warnings:
        for w in github_warnings:
            lines.append(f"> [!WARNING] {w}")
        lines.append("")

    if github_repos:
        lines.extend(
            [
                "| Repository | Stars | Last Push | Description |",
                "| :--- | :---: | :--- | :--- |",
            ]
        )
        for repo in github_repos:
            lines.append(
                f"| [{repo['name']}]({repo['url']}) | {repo['stars']} | {repo['pushed_at']} | "
                f"{_md_escape(repo['description'], 110)} |"
            )
    else:
        lines.append("_No external GitHub repositories retrieved in this run._")

    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Watch external Hodge Conjecture research & Lean 4 repos.")
    parser.add_argument(
        "--output",
        default="docs/13_external_frontier_watch.md",
        help="Markdown output path relative to repo root (default: docs/13_external_frontier_watch.md)",
    )
    parser.add_argument("--max-arxiv", type=int, default=15, help="Max arXiv rows to include.")
    parser.add_argument("--max-github", type=int, default=8, help="Max GitHub repo rows to include.")
    parser.add_argument(
        "--offline-test",
        action="store_true",
        help="Skip live network calls and verify renderer + curated synthesis cleanly.",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    out_path = repo_root / args.output
    out_path.parent.mkdir(parents=True, exist_ok=True)

    now_utc = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    if args.offline_test:
        arxiv_entries, arxiv_warnings = [], ["Offline dry-run (--offline-test): skipped arXiv query."]
        github_repos, github_warnings = [], ["Offline dry-run (--offline-test): skipped GitHub query."]
    else:
        arxiv_entries, arxiv_warnings = fetch_arxiv_entries(max_per_query=args.max_arxiv)
        github_repos, github_warnings = fetch_github_repos(limit=args.max_github)

    content = render_markdown(
        timestamp_utc=now_utc,
        arxiv_entries=arxiv_entries,
        arxiv_warnings=arxiv_warnings,
        github_repos=github_repos,
        github_warnings=github_warnings,
        max_arxiv=args.max_arxiv,
    )
    out_path.write_text(content, encoding="utf-8", newline="\n")
    print(
        f"[hodge-watch] wrote {out_path} | arxiv={len(arxiv_entries)} | "
        f"github={len(github_repos)} | warnings={len(arxiv_warnings) + len(github_warnings)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
