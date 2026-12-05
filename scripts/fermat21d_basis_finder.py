#!/usr/bin/env python3
"""
Exact 21-dimensional H^{2,2} basis finder and rational/integer Gram certificate
generator for the smooth Fermat cubic fourfold V(sum_{i=0}^5 X_i^3) subset P^5_C.

Enumerates all 405 = 15 * 27 linear planes P_{sigma, a, b, c} lying on the
Fermat cubic fourfold, computes their exact intersection pairing over Q(omega),
verifies rank 21 across all 405 planes, extracts the hyperplane class h^2 plus
20 primitive basis planes, and emits exact integer certificates:
  - G21: 21x21 intersection matrix on (h^2, [P_{b0}], ..., [P_{b19}])
  - G21_adj9 = 9 * G21^{-1}
  - G20: 20x20 primitive Gram matrix on u_i = 3[P_{b_i}] - h^2
  - G20_adj81 = 81 * G20^{-1}
  - LDL^T integer certificate: 13824 * G21 = L24 * diag(D24) * L24^T
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import math
from typing import List, Sequence, Tuple

QOmega = Tuple[Fraction, Fraction]  # a + b * omega with omega^2 = -1 - omega
ZERO: QOmega = (Fraction(0), Fraction(0))
ONE: QOmega = (Fraction(1), Fraction(0))
OMEGA: QOmega = (Fraction(0), Fraction(1))
OMEGA2: QOmega = (Fraction(-1), Fraction(-1))
POWS: Tuple[QOmega, ...] = (ONE, OMEGA, OMEGA2)


def qsub(x: QOmega, y: QOmega) -> QOmega:
    return (x[0] - y[0], x[1] - y[1])


def qmul(x: QOmega, y: QOmega) -> QOmega:
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def qinv(x: QOmega) -> QOmega:
    a, b = x
    norm = a * a - a * b + b * b
    return ((a - b) / norm, (-b) / norm)


def all_pairings(elts: List[int]) -> List[Tuple[Tuple[int, int], ...]]:
    if not elts:
        return [()]
    first = elts[0]
    out: List[Tuple[Tuple[int, int], ...]] = []
    for idx in range(1, len(elts)):
        second = elts[idx]
        rest = elts[1:idx] + elts[idx + 1 :]
        for sub in all_pairings(rest):
            out.append(((first, second),) + sub)
    return out


def build_405_planes():
    planes = []
    for pairing in all_pairings(list(range(6))):
        for a, b, c in itertools.product(range(3), repeat=3):
            rows = []
            for (i, j), exp in zip(pairing, (a, b, c)):
                row = [ZERO] * 6
                row[i] = ONE
                row[j] = POWS[exp]
                rows.append(row)
            planes.append((pairing, (a, b, c), rows))
    assert len(planes) == 405
    return planes


def rank_qomega(mat: List[List[QOmega]]) -> int:
    m_work = [list(r) for r in mat]
    rows_n, cols_n = len(m_work), len(m_work[0])
    r = 0
    for col in range(cols_n):
        piv = next((row for row in range(r, rows_n) if m_work[row][col] != ZERO), None)
        if piv is None:
            continue
        m_work[r], m_work[piv] = m_work[piv], m_work[r]
        inv_p = qinv(m_work[r][col])
        m_work[r] = [qmul(x, inv_p) for x in m_work[r]]
        for row in range(rows_n):
            if row != r and m_work[row][col] != ZERO:
                fac = m_work[row][col]
                m_work[row] = [qsub(m_work[row][k], qmul(fac, m_work[r][k])) for k in range(cols_n)]
        r += 1
    return r


def plane_intersection(p1, p2) -> int:
    dim_sol = 6 - rank_qomega(p1[2] + p2[2])
    return {3: 3, 2: -1, 1: 1, 0: 0}[dim_sol]


def invert_rational_matrix(mat: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(mat)
    aug = [list(mat[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def ldlt_decomposition(mat: List[List[Fraction]]):
    n = len(mat)
    l_mat = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    d_vec = [Fraction(0)] * n
    for j in range(n):
        d_vec[j] = mat[j][j] - sum(l_mat[j][k] * l_mat[j][k] * d_vec[k] for k in range(j))
        for i in range(j + 1, n):
            num = mat[i][j] - sum(l_mat[i][k] * l_mat[j][k] * d_vec[k] for k in range(j))
            l_mat[i][j] = num / d_vec[j]
    return l_mat, d_vec


def mat_mul_int(a: List[List[int]], b: List[List[int]]) -> List[List[int]]:
    n = len(a)
    m = len(b[0])
    inner = len(b)
    return [[sum(a[i][k] * b[k][j] for k in range(inner)) for j in range(m)] for i in range(n)]


def verify_all_405_rank21(planes, basis21_indices: Sequence[int]) -> None:
    g21_full = [
        [Fraction(plane_intersection(planes[i], planes[j])) for j in basis21_indices]
        for i in basis21_indices
    ]
    inv21 = invert_rational_matrix(g21_full)
    for idx in range(len(planes)):
        v = [Fraction(plane_intersection(planes[b], planes[idx])) for b in basis21_indices]
        coeffs = [sum(inv21[i][j] * v[j] for j in range(21)) for i in range(21)]
        norm_sq = sum(v[i] * coeffs[i] for i in range(21))
        assert norm_sq == 3, f"Plane {idx} outside 21-plane span!"


def format_int_matrix_lean(name: str, mat: List[List[int]]) -> List[str]:
    n = len(mat)
    lines = [f"private def {name} : List (List ℤ) := ["]
    for idx, row in enumerate(mat):
        sep = "," if idx + 1 < n else ""
        row_str = ", ".join(str(x) for x in row)
        candidate = f"  [{row_str}]{sep}"
        if len(candidate) <= 98:
            lines.append(candidate)
        else:
            lines.append("  [")
            cur = "    "
            for j, val in enumerate(row):
                piece = f"{val}" + (", " if j + 1 < n else "")
                if len(cur) + len(piece) > 96:
                    lines.append(cur.rstrip())
                    cur = "    " + piece
                else:
                    cur += piece
            if cur.strip():
                lines.append(cur.rstrip())
            lines.append(f"  ]{sep}")
    lines.append("]")
    return lines


def compute_certificates():
    planes = build_405_planes()
    full_basis_21 = [
        0, 1, 2, 3, 4, 9, 10, 12, 13, 27, 28, 36, 37, 81, 82, 84, 85, 108, 109, 189, 190
    ]
    verify_all_405_rank21(planes, full_basis_21)

    # Dropping index 2 gives h^2 = [P_0] + [P_1] + [P_2], yielding (h^2, P_b0, ..., P_b19).
    basis20 = [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 36, 37, 81, 82, 84, 85, 108, 109, 189, 190]
    g21_q = [[Fraction(0)] * 21 for _ in range(21)]
    g21_q[0][0] = Fraction(3)
    for i in range(20):
        g21_q[0][i + 1] = Fraction(1)
        g21_q[i + 1][0] = Fraction(1)
        for j in range(20):
            g21_q[i + 1][j + 1] = Fraction(plane_intersection(planes[basis20[i]], planes[basis20[j]]))

    g21_int = [[int(x) for x in row] for row in g21_q]
    g21_inv_q = invert_rational_matrix(g21_q)
    g21_adj9 = [[int(9 * x) for x in row] for row in g21_inv_q]
    assert all(9 * x == int(9 * x) for row in g21_inv_q for x in row)
    assert mat_mul_int(g21_int, g21_adj9) == [[9 if i == j else 0 for j in range(21)] for i in range(21)]

    # Primitive 20x20 Gram matrix for u_i = 3[P_{b_i}] - h^2
    g20_q = [[Fraction(9 * g21_int[i + 1][j + 1] - 3) for j in range(20)] for i in range(20)]
    g20_int = [[int(x) for x in row] for row in g20_q]
    g20_inv_q = invert_rational_matrix(g20_q)
    g20_adj81 = [[int(81 * x) for x in row] for row in g20_inv_q]
    assert all(81 * x == int(81 * x) for row in g20_inv_q for x in row)
    assert mat_mul_int(g20_int, g20_adj81) == [[81 if i == j else 0 for j in range(20)] for i in range(20)]

    # Integer-scaled LDL^T certificate for G21: 13824 * G21 = L24 * diag(D24) * L24^T
    l_q, d_q = ldlt_decomposition(g21_q)
    assert all(d > 0 for d in d_q)
    assert math.prod(d_q) == 27
    l24_int = [[int(24 * x) for x in row] for row in l_q]
    d24_int = [int(24 * d) for d in d_q]
    assert all(24 * x == int(24 * x) for row in l_q for x in row)
    assert all(24 * d == int(24 * d) for d in d_q)
    for i in range(21):
        for j in range(21):
            rhs = sum(l24_int[i][k] * d24_int[k] * l24_int[j][k] for k in range(21))
            assert 13824 * g21_int[i][j] == rhs

    # Verify relation [P_2] = h^2 - [P_0] - [P_1] on all 21 basis elements
    for k in range(21):
        expected = 1 if k == 0 else plane_intersection(planes[2], planes[basis20[k - 1]])
        assert g21_int[0][k] - g21_int[1][k] - g21_int[2][k] == expected

    specs = []
    for idx in basis20:
        pair, exps, _ = planes[idx]
        flat = [pair[0][0], pair[0][1], pair[1][0], pair[1][1], pair[2][0], pair[2][1]]
        specs.append((flat, exps))

    return {
        "basis20": basis20,
        "specs": specs,
        "g21": g21_int,
        "g21_adj9": g21_adj9,
        "g20": g20_int,
        "g20_adj81": g20_adj81,
        "l24": l24_int,
        "d24": d24_int,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Fermat 21D Gram certificate generator")
    parser.add_argument("--emit-lean", action="store_true", help="Print Lean 4 table literals")
    args = parser.parse_args()

    certs = compute_certificates()
    print("Verified all 405 Fermat planes span exact rank 21 (det G21 = 27).")
    print("Exact G21 * G21_adj9 == 9 * I_21: OK")
    print("Exact G20 * G20_adj81 == 81 * I_20: OK")
    print("Exact 13824 * G21 == L24 * diag(D24) * L24^T with D24 > 0: OK")

    if args.emit_lean:
        print("\n-- Lean 4 Certificate Tables --")
        for name, key in [
            ("g21Rows", "g21"),
            ("g21Adj9Rows", "g21_adj9"),
            ("g20Rows", "g20"),
            ("g20Adj81Rows", "g20_adj81"),
            ("l24Rows", "l24"),
        ]:
            for line in format_int_matrix_lean(name, certs[key]):
                print(line)
        print(f"private def d24List : List ℤ := [{', '.join(str(x) for x in certs['d24'])}]")
        print("private def basis20PlaneTuples : List (List Nat × List Nat) := [")
        for idx, (flat, exps) in enumerate(certs["specs"]):
            sep = "," if idx + 1 < len(certs["specs"]) else ""
            print(f"  ({flat}, {list(exps)}){sep}")
        print("]")


if __name__ == "__main__":
    main()
