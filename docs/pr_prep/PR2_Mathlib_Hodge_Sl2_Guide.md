# Mathlib4 PR #2 Roadmap — Splitting `PureHodgeAndSl2PR.lean`

Once PR #1 (`ExteriorPower.HodgeStar` TODOs) is submitted/reviewed and you are familiar with Mathlib4 CI, split [PureHodgeAndSl2PR.lean](../../HodgeConjectureLean/MathlibPR/PureHodgeAndSl2PR.lean) (which already imports **only Mathlib4**) into two bite-sized (~200–350 line) PRs so reviewers can evaluate each design cleanly.

---

## 1. Suggested Split & Target Paths

### PR #2a: `Mathlib/LinearAlgebra/Hodge/PureHodgeStructure.lean` (or after Zulip RFC)
- `conjQ`, `conjTensor`, `conjTensor_conjTensor` (`ℂ ⊗[ℚ] V` conjugation).
- `PureHodgeStructure k` (`H : Fin (k + 1) → Submodule ℂ (ℂ ⊗[ℚ] V)`, `DirectSum.IsInternal`, `hodge_symm`).
- `hodgeFiltration`, `hodgeFiltration_antitone`, `hodge_from_filtration` (`F^p ∩ conj(F^{k-p}) = H^{p, k-p}`), `hodgeClasses`, `PureHodgeMorphism`, `hodgeClasses_map_mem`.
- **Note**: Before opening PR #2a, start a short Zulip thread in `#mathlib4` / `#algebraic geometry` (written in your own words) asking maintainers whether they prefer `PureHodgeStructure k` over `ℚ` or generalized over any subfield `K ⊆ ℂ` (e.g. `ℝ` vs `ℚ`) and which `Mathlib.LinearAlgebra` vs `Mathlib.Geometry` folder they recommend.

### PR #2b: `Mathlib/Algebra/Lie/HardLefschetzSl2.lean`
- `AbstractKahlerPackage K n` over any `[Field K] [CharZero K]`: graded `K`-vector spaces `V : ℕ → Type u`, degree-2 operator `L : ∀ k, V k →ₗ[K] V (k + 2)`, Hard Lefschetz bijectivity `∀ k ≤ n, Bijective (Lpow k (n - k))`.
- Unconditional `Lpow_injective_of_le`, `primitiveSubspace`, `primitive_isCompl_range_L`, and **`abstractKahler_isSl2Triple`** constructing `IsSl2Triple` on `⨁ k : Fin (2 * n + 1), V k`.
- Because `AbstractKahlerPackage` has **zero Hodge-theoretic dependencies**, it applies equally to projective varieties, compact Kähler manifolds, intersection cohomology, and matroid Chow rings (Adiprasito–Huh–Katz).

---

## 2. Mathlib4 AI & Community Hygiene Reminder

- Keep each PR small, zero-`sorry`, zero-warning, line length `<= 100` chars.
- Write the Zulip RFC, PR description, and reviewer replies **in your own human words**, and transparently disclose AI code-generation assistance in the PR body.
