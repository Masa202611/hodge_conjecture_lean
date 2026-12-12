#!/usr/bin/env python3
"""
Merlin-Arthur Algebraic Cycle & Gram Certificate Bridge (Python Stdlib Only).

Implements an asymmetric verification pipeline for Hodge Conjecture fourfold/sixfold
lattice witnesses:
  - Merlin (this Python script): takes any positive-definite integer intersection
    matrix G in M_r(Z), computes its exact rational inverse and LDL^T factorization,
    clears denominators to produce purely integral matrices (G_adj, s) with G * G_adj = s * I
    and (L_int, D_int, scale) with scale * G = L_int * diag(D_int) * L_int^T (D_int > 0),
    and optionally derives the orthogonal primitive Gram matrix G_prim from a hyperplane class.
  - Arthur (Lean 4 kernel): checks these exact integer identities via computable
    List.range / listGetZ arithmetic and `rfl` (zero `native_decide`, zero `sorry`).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Dict, List, Sequence, Tuple


@dataclass(frozen=True)
class MerlinArthurCertificate:
    name: str
    g_int: List[List[int]]
    inv_scale: int
    g_adj: List[List[int]]
    ldlt_scale: int
    l_int: List[List[int]]
    d_int: List[int]
    det_num: int
    det_den: int


def _to_fraction_matrix(mat: Sequence[Sequence[int | Fraction]]) -> List[List[Fraction]]:
    return [[Fraction(x) for x in row] for row in mat]


def mat_mul_int(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    n = len(a)
    if n == 0:
        return []
    m = len(b[0])
    inner = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(inner)) for j in range(m)]
        for i in range(n)
    ]


def invert_rational_matrix(mat: Sequence[Sequence[int | Fraction]]) -> List[List[Fraction]]:
    n = len(mat)
    if n == 0:
        return []
    aug = [
        [Fraction(x) for x in mat[i]] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Matrix is singular and cannot be inverted")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def ldlt_decomposition(
    mat: Sequence[Sequence[int | Fraction]],
) -> Tuple[List[List[Fraction]], List[Fraction]]:
    q_mat = _to_fraction_matrix(mat)
    n = len(q_mat)
    for i in range(n):
        for j in range(n):
            if q_mat[i][j] != q_mat[j][i]:
                raise ValueError(f"Matrix is not symmetric at ({i}, {j})")
    l_mat = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    d_vec = [Fraction(0)] * n
    for j in range(n):
        d_val = q_mat[j][j] - sum(l_mat[j][k] * l_mat[j][k] * d_vec[k] for k in range(j))
        if d_val <= 0:
            raise ValueError(f"Matrix is not strictly positive definite at pivot {j}: D[{j}]={d_val}")
        d_vec[j] = d_val
        for i in range(j + 1, n):
            num = q_mat[i][j] - sum(l_mat[i][k] * l_mat[j][k] * d_vec[k] for k in range(j))
            l_mat[i][j] = num / d_val
    return l_mat, d_vec


def clear_denominators_inverse(g_int: Sequence[Sequence[int]]) -> Tuple[int, List[List[int]]]:
    inv_q = invert_rational_matrix(g_int)
    dens = [x.denominator for row in inv_q for x in row]
    scale_s = math.lcm(*dens) if dens else 1
    g_adj = [[int(scale_s * x) for x in row] for row in inv_q]
    return scale_s, g_adj


def clear_denominators_ldlt(
    g_int: Sequence[Sequence[int]],
) -> Tuple[int, List[List[int]], List[int]]:
    l_q, d_q = ldlt_decomposition(g_int)
    l_lcm = math.lcm(*(x.denominator for row in l_q for x in row)) if l_q else 1
    d_lcm = math.lcm(*(x.denominator for x in d_q)) if d_q else 1
    l_int = [[int(l_lcm * x) for x in row] for row in l_q]
    d_int = [int(d_lcm * x) for x in d_q]
    scale = l_lcm * l_lcm * d_lcm
    common = math.gcd(scale, *d_int)
    if common > 1:
        scale //= common
        d_int = [d // common for d in d_int]
    return scale, l_int, d_int


def primitive_gram_from_hyperplane(g_int: Sequence[Sequence[int]], h_idx: int = 0) -> List[List[int]]:
    n = len(g_int)
    h_self = g_int[h_idx][h_idx]
    if h_self <= 0:
        raise ValueError("Hyperplane self-intersection must be strictly positive")
    indices = [i for i in range(n) if i != h_idx]
    prim_vecs = []
    for i in indices:
        vec = [0] * n
        vec[i] = h_self
        vec[h_idx] -= g_int[h_idx][i]
        prim_vecs.append(vec)
    r = len(prim_vecs)
    g_prim: List[List[int]] = [[0] * r for _ in range(r)]
    for a in range(r):
        for b in range(r):
            g_prim[a][b] = sum(
                prim_vecs[a][p] * g_int[p][q] * prim_vecs[b][q]
                for p in range(n)
                for q in range(n)
            )
    return g_prim


def build_certificate(name: str, g_int: Sequence[Sequence[int]]) -> MerlinArthurCertificate:
    g_clean = [[int(x) for x in row] for row in g_int]
    inv_scale, g_adj = clear_denominators_inverse(g_clean)
    ldlt_scale, l_int, d_int = clear_denominators_ldlt(g_clean)
    _, d_q = ldlt_decomposition(g_clean)
    det_q = math.prod(d_q) if d_q else Fraction(1)
    cert = MerlinArthurCertificate(
        name=name,
        g_int=g_clean,
        inv_scale=inv_scale,
        g_adj=g_adj,
        ldlt_scale=ldlt_scale,
        l_int=l_int,
        d_int=d_int,
        det_num=det_q.numerator,
        det_den=det_q.denominator,
    )
    verify_certificate(cert)
    return cert


def verify_certificate(cert: MerlinArthurCertificate) -> None:
    n = len(cert.g_int)
    assert cert.inv_scale > 0, f"{cert.name}: inv_scale must be positive"
    assert cert.ldlt_scale > 0, f"{cert.name}: ldlt_scale must be positive"
    assert all(d > 0 for d in cert.d_int), f"{cert.name}: diagonal entries must all be positive"
    prod = mat_mul_int(cert.g_int, cert.g_adj)
    expected_inv = [[cert.inv_scale if i == j else 0 for j in range(n)] for i in range(n)]
    assert prod == expected_inv, f"{cert.name}: G * G_adj != s * I"
    prod_rev = mat_mul_int(cert.g_adj, cert.g_int)
    assert prod_rev == expected_inv, f"{cert.name}: G_adj * G != s * I"
    for i in range(n):
        for j in range(n):
            lhs = cert.ldlt_scale * cert.g_int[i][j]
            rhs = sum(cert.l_int[i][k] * cert.d_int[k] * cert.l_int[j][k] for k in range(n))
            assert lhs == rhs, f"{cert.name}: LDL^T mismatch at ({i}, {j}): {lhs} != {rhs}"


def format_int_matrix_lean(name: str, mat: Sequence[Sequence[int]], private: bool = True) -> List[str]:
    vis = "private " if private else ""
    n = len(mat)
    lines = [f"{vis}def {name} : List (List ℤ) := ["]
    for idx, row in enumerate(mat):
        sep = "," if idx + 1 < n else ""
        row_str = ", ".join(str(x) for x in row)
        lines.append(f"  [{row_str}]{sep}")
    lines.append("]")
    return lines


def format_int_list_lean(name: str, vals: Sequence[int], private: bool = True) -> str:
    vis = "private " if private else ""
    return f"{vis}def {name} : List ℤ := [{', '.join(str(x) for x in vals)}]"


def emit_lean_certificate(prefix: str, g_int: Sequence[Sequence[int]], include_primitive: bool = True) -> str:
    cert = build_certificate(prefix, g_int)
    out: List[str] = [
        f"-- Merlin-Arthur certificate for {prefix} (det = {cert.det_num}/{cert.det_den})",
        *format_int_matrix_lean(f"{prefix}Rows", cert.g_int),
        *format_int_matrix_lean(f"{prefix}AdjRows", cert.g_adj),
        *format_int_matrix_lean(f"{prefix}LDLtL", cert.l_int),
        format_int_list_lean(f"{prefix}LDLtD", cert.d_int),
        f"-- inv_scale = {cert.inv_scale}, ldlt_scale = {cert.ldlt_scale}",
    ]
    if include_primitive and len(g_int) >= 2:
        g_prim = primitive_gram_from_hyperplane(g_int, 0)
        pcert = build_certificate(f"{prefix}Prim", g_prim)
        out.extend([
            f"-- Primitive orthogonal Gram certificate (det = {pcert.det_num}/{pcert.det_den})",
            *format_int_matrix_lean(f"{prefix}PrimRows", pcert.g_int),
            *format_int_matrix_lean(f"{prefix}PrimAdjRows", pcert.g_adj),
            *format_int_matrix_lean(f"{prefix}PrimLDLtL", pcert.l_int),
            format_int_list_lean(f"{prefix}PrimLDLtD", pcert.d_int),
            f"-- prim_inv_scale = {pcert.inv_scale}, prim_ldlt_scale = {pcert.ldlt_scale}",
        ])
    return "\n".join(out)


def run_self_test() -> None:
    benchmarks: Dict[str, Tuple[List[List[int]], int]] = {
        "hassett_C8_2x2": ([[3, 1], [1, 3]], 8),
        "fermat_two_planes_3x3": ([[3, 1, 1], [1, 3, 0], [1, 0, 3]], 21),
        "klein_two_planes_3x3": ([[3, 1, 1], [1, 3, 0], [1, 0, 3]], 21),
        "split_weil_sixfold_3x3": ([[6, 0, 0], [0, 2, 0], [0, 0, 2]], 24),
        "hassett_C14_2x2": ([[3, 4], [4, 10]], 14),
        "verra_fourfold_3x3": ([[12, 2, 4], [2, 2, 0], [4, 0, 2]], 8),
        "sammarco_verra_involution_3x3": ([[12, 4, 4], [4, 6, 2], [4, 2, 6]], 256),
    }
    for label, (mat, expected_det) in benchmarks.items():
        cert = build_certificate(label, mat)
        assert cert.det_num == expected_det and cert.det_den == 1, (
            f"{label}: expected det {expected_det}, got {cert.det_num}/{cert.det_den}"
        )
        g_prim = primitive_gram_from_hyperplane(mat, 0)
        pcert = build_certificate(f"{label}_prim", g_prim)
        print(
            f"[OK] {label}: rank={len(mat)}, det={cert.det_num}, "
            f"inv_scale={cert.inv_scale}, ldlt_scale={cert.ldlt_scale} | "
            f"prim_rank={len(g_prim)}, prim_det={pcert.det_num}, prim_inv_scale={pcert.inv_scale}"
        )
    klein_prim = primitive_gram_from_hyperplane(benchmarks["klein_two_planes_3x3"][0], 0)
    assert klein_prim == [[24, -3], [-3, 24]], f"Unexpected Klein prim Gram: {klein_prim}"
    print("[OK] Klein primitive 2x2 Gram == [[24, -3], [-3, 24]] (det = 567)")
    weil6_prim = primitive_gram_from_hyperplane(benchmarks["split_weil_sixfold_3x3"][0], 0)
    assert weil6_prim == [[72, 0], [0, 72]], f"Unexpected Split Weil 6-fold prim Gram: {weil6_prim}"
    print("[OK] Split Weil 6-fold primitive 2x2 Gram == [[72, 0], [0, 72]] (det = 5184)")
    sam_mat = benchmarks["sammarco_verra_involution_3x3"][0]
    perm = (0, 2, 1)
    sam_swapped = [[sam_mat[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    assert sam_swapped == sam_mat, f"Sammarco matrix not tau-invariant: {sam_swapped}"
    print("[OK] Sammarco Verra 3x3 Gram == [[12,4,4],[4,6,2],[4,2,6]] is tau-invariant (det = 256)")


def main() -> None:
    parser = argparse.ArgumentParser(description="Merlin-Arthur Hodge Gram certificate generator")
    parser.add_argument("--self-test", action="store_true", help="Run exact benchmark verification")
    parser.add_argument(
        "--emit-klein",
        action="store_true",
        help="Emit Lean 4 certificate tables for Klein cubic fourfold",
    )
    parser.add_argument(
        "--emit-weil6",
        action="store_true",
        help="Emit Lean 4 certificate tables for split Weil abelian sixfold",
    )
    parser.add_argument(
        "--emit-c14",
        action="store_true",
        help="Emit Lean 4 certificate tables for Hassett C14 cubic fourfold",
    )
    parser.add_argument(
        "--emit-verra",
        action="store_true",
        help="Emit Lean 4 certificate tables for smooth Verra fourfold",
    )
    parser.add_argument(
        "--emit-sammarco",
        action="store_true",
        help="Emit Lean 4 certificate tables for Sammarco involution Verra fourfold",
    )
    args = parser.parse_args()

    if args.self_test or (
        not args.emit_klein
        and not args.emit_weil6
        and not args.emit_c14
        and not args.emit_verra
        and not args.emit_sammarco
    ):
        run_self_test()
    if args.emit_klein:
        print()
        print(emit_lean_certificate("klein", [[3, 1, 1], [1, 3, 0], [1, 0, 3]], include_primitive=True))
    if args.emit_weil6:
        print()
        print(emit_lean_certificate("weil6", [[6, 0, 0], [0, 2, 0], [0, 0, 2]], include_primitive=True))
    if args.emit_c14:
        print()
        print(emit_lean_certificate("c14", [[3, 4], [4, 10]], include_primitive=True))
    if args.emit_verra:
        print()
        print(emit_lean_certificate("verra", [[12, 2, 4], [2, 2, 0], [4, 0, 2]], include_primitive=True))
    if args.emit_sammarco:
        print()
        print(emit_lean_certificate("sammarco", [[12, 4, 4], [4, 6, 2], [4, 2, 6]], include_primitive=True))


if __name__ == "__main__":
    main()
