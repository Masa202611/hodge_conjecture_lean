# Mathlib4 PR #1 Guide — Completing `ExteriorPower.HodgeStar` `## TODO`s

## 1. Why This Is the Highest-ROI Mathlib4 PR

`Mathlib/LinearAlgebra/ExteriorPower/HodgeStar.lean` (authored in 2026 by Kirill Kondrashov and Oliver Nash) currently has 65 lines and ends with an explicit `## TODO` block asking for:
1. `Δ * B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) = B.exteriorPower k x y`
2. `Δ • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x`
3. Development of the common `Δ = 1` case.

Our staging file [ExteriorPowerHodgeStarPR.lean](../../HodgeConjectureLean/MathlibPR/ExteriorPowerHodgeStarPR.lean) **imports only Mathlib4** and resolves **all three TODOs over any commutative ring `R`**, plus uncovers an important edge case:
- **TODO #1** (`exteriorPower_bilinForm_hodgeStar_hodgeStar`) holds for **every** bijective bilinear form `B` without symmetry!
- **TODO #2** (`hodgeStar_hodgeStar`) is **false in general without `B.IsSymm`** — proved explicitly by `skew2D_hodgeStar_hodgeStar_ne_neg` (even with `Δ = 1`), whereas the general non-symmetric law is `hodgeStar_flip_hodgeStar` (`hodgeStar B.flip ... (hodgeStar B ... x)`).

---

## 2. Mandatory Mathlib4 AI Policy (Read Before Opening PR!)

Per Mathlib4's official guidelines:
1. **Lean code assisted by AI is permitted with explicit disclosure**: state briefly in the PR description which tool assisted with the Lean code/proofs (and apply/mention `LLM-generated` if requested).
2. **NEVER use an LLM to write PR descriptions, GitHub comments, or Zulip discussions.** Write the short PR summary and review replies in your own words (simple, brief English from non-native speakers is explicitly welcomed).

---

## 3. Exact Steps to Submit PR #1 to `leanprover-community/mathlib4`

1. **Fork and clone** `leanprover-community/mathlib4` locally:
   ```powershell
   git clone https://github.com/Masa202611/mathlib4.git
   cd mathlib4
   git remote add upstream https://github.com/leanprover-community/mathlib4.git
   lake exe cache get
   git checkout -b exterior-power-hodge-star-todos
   ```
2. **Integrate into `Mathlib/LinearAlgebra/ExteriorPower/HodgeStar.lean`**:
   - Add imports `public import Mathlib.LinearAlgebra.Dual.Basis` and `public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic` (and move `powersetCard_sign_mul_compl` to `ExteriorAlgebra/Basis.lean` or keep it `private` in `HodgeStar.lean`, respecting Mathlib4's `assert_not_exists` / import-graph lints and `section`/`namespace exteriorPower`).
   - Copy the proven declarations from [ExteriorPowerHodgeStarPR.lean](../../HodgeConjectureLean/MathlibPR/ExteriorPowerHodgeStarPR.lean) into `namespace exteriorPower`, keeping lines `<= 100` chars and adding `#adaptation_note` / updated `## Main definitions / results` and `## TODO` docstrings.
3. **Run Mathlib4 local checks before pushing**:
   ```powershell
   lake build Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
   lake exe lint Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
   ```
4. **Draft your short human-written PR summary** (write in your own words — example structure only, **do not copy-paste verbatim**):
   - Say you resolved the `## TODO` identities in `Mathlib/LinearAlgebra/ExteriorPower/HodgeStar.lean` for general `Δ` and `Δ = 1`.
   - Mention the dual-basis finding: the isometry holds for arbitrary bijective `B`, while `hodgeStar ∘ hodgeStar = (-1)^(k*l)` requires `B.IsSymm` (otherwise `hodgeStar B.flip ∘ hodgeStar B` holds, with a 2D skew counterexample).
   - Disclose that Antigravity / Gemini assisted in drafting and verifying the Lean 4 proofs, and that all proofs were reviewed and checked locally with `lake build` and linters.
