# Technical Report Draft (`paper/`)

This directory contains the English LaTeX preprint / technical note accompanying [`hodge_conjecture_lean`](https://github.com/Masa202611/hodge_conjecture_lean) (`v0.7.0`), prepared for Zenodo / Overleaf / arXiv (`cs.LO` / `math.AG`).

## Contents

- `main.tex` — Complete technical paper manuscript (Epistemic scope, `ExteriorPower.HodgeStar` TODO proofs + skew counterexample, `PureHodgeStructure` & constructive Hard Lefschetz $\mathfrak{sl}_2$-triples, obstruction witnesses, explicit-hypothesis 2025–2026 frontier interfaces, companion 50-digit LLL experiments, reproducibility, and AI-assistance disclosure).
- `references.bib` — BibTeX database citing Lean 4 / Mathlib4, Kondrashov–Nash's `ExteriorPower.HodgeStar`, classical Hodge theory literature, and 2024–2026 frontier preprints.

## Building PDF (Overleaf or Local TeX Live / MiKTeX)

Upload `main.tex` and `references.bib` to Overleaf, or compile locally with:

```bash
latexmk -pdf -interaction=nonstopmode main.tex
```

Or step-by-step:

```bash
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Epistemic & Attribution Compliance

- The paper **does not claim a proof of the general Hodge Conjecture** ($\dim_\mathbb{C} X \ge 4$, open Clay Millennium Problem).
- Upstream `Mathlib.LinearAlgebra.ExteriorPower.HodgeStar` and `WedgePairing` contributions by Kirill Kondrashov and Oliver Nash (Apache 2.0) are explicitly credited.
- AI assistance (Antigravity / Gemini) in Lean 4 proof drafting and manuscript preparation is transparently disclosed, with all Lean 4 claims verified directly by `lake build` and `HodgeConjectureLean/Verify.lean`.
