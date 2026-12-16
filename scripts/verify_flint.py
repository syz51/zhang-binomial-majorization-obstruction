#!/usr/bin/env python3
"""Independent 60-digit FLINT/Arb and exact SymPy verification suite.

Cross-checks every concrete numerical constant, symbolic identity, witness,
counterexample, Table 1 entry (k = 3..10), and empirical GUE benchmark cited in
the manuscript and certified end-to-end in Lean 4 across five kernels.
"""

from __future__ import annotations

from math import comb

import flint
import numpy as np
import sympy as sp

flint.ctx.dps = 60


def symm_binomial_op(A: sp.Matrix, B: sp.Matrix, k: int) -> sp.Matrix:
    """Exact symbolic/rational symmetric binomial operator R_k(A, B)."""
    tot = sp.zeros(A.rows)
    for p in range(k + 1):
        tot += sp.binomial(k, p) * (A**p * B ** (k - p) + B ** (k - p) * A**p)
    return sp.Rational(1, 2) * tot


def sp_mat_to_acb(M: sp.Matrix) -> flint.acb_mat:
    """Convert an exact rational SymPy matrix into a 60-digit FLINT acb_mat."""
    return flint.acb_mat(
        [
            [
                flint.acb(
                    flint.arb(int(sp.Rational(M[i, j]).p))
                    / flint.arb(int(sp.Rational(M[i, j]).q)),
                    0,
                )
                for j in range(M.cols)
            ]
            for i in range(M.rows)
        ]
    )


def acb_mat_herm_eigs(M: flint.acb_mat) -> list[flint.arb]:
    """Compute real eigenvalues of a Hermitian matrix via 60-digit FLINT acb_mat.eig()."""
    vals = M.eig()
    tol = flint.arb("1e-45")
    reals: list[flint.arb] = []
    for v in vals:
        assert abs(v.imag) < tol, f"Non-real eigenvalue: {v}"
        reals.append(v.real)
    reals.sort(key=lambda x: float(x.mid()), reverse=True)
    return reals


def check_1_d2_and_d3_classification() -> None:
    print("=== Check 1: Theorem 1 (2x2 Classification) & Remark 3 (3x3 Positive-Trace Counterexample) ===")
    # 1a. Commuting pair equality check
    A_c = sp.Matrix([[2, 1], [1, 2]])
    B_c = sp.Matrix([[-1, 3], [3, -1]])
    assert A_c * B_c == B_c * A_c
    for k in range(7):
        assert sp.simplify(symm_binomial_op(A_c, B_c, k) - (A_c + B_c) ** k) == sp.zeros(2)
    print("  [PASS] Commuting pair equality R_k(A, B) = (A + B)^k verified for k = 0..6")

    # 1b. Noncommuting 2x2 negative-trace counterexample at odd k = 5, 7
    Az = sp.Matrix([[1, 0], [0, -1]])
    Bx = sp.Matrix([[0, 1], [1, 0]])
    A_neg = -sp.eye(2) + Az
    B_neg = Bx
    H_neg = A_neg + B_neg
    assert H_neg.trace() == -2
    assert sp.simplify((symm_binomial_op(A_neg, B_neg, 5) - H_neg**5).trace()) == -40
    assert sp.simplify((symm_binomial_op(A_neg, B_neg, 7) - H_neg**7).trace()) == -616
    print("  [PASS] 2x2 negative-trace witness (tr(H)=-2): tr(D_5) = -40, tr(D_7) = -616")

    # 1c. Kumar-Meka Footnote 2 counterexample
    A_km = -sp.Matrix([[1, 0], [0, 0]])
    B_km = -sp.Matrix([[1, 1], [1, 1]])
    H_km = A_km + B_km
    assert H_km.trace() == -3
    assert sp.simplify((H_km**5).trace()) == -123
    assert sp.simplify(symm_binomial_op(A_km, B_km, 5).trace()) == -138
    print("  [PASS] Kumar-Meka Footnote 2 witness: tr(H)=-3, tr(R_5)=-138 < -123=tr(H^5)")

    # 1d. Remark 3: 3x3 positive-trace counterexample for odd k = 5, 7, 9, 11
    A_d3 = sp.Matrix([[4, 0, 0], [0, 0, 0], [0, 0, -2]])
    B_d3 = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    H_d3 = A_d3 + B_d3
    assert H_d3.trace() == 2
    expected_d3 = {5: -40, 7: -616, 9: -7056, 11: -72336}
    for k, exp_gap in expected_d3.items():
        gap = sp.simplify((symm_binomial_op(A_d3, B_d3, k) - H_d3**k).trace())
        assert gap == exp_gap, f"k={k}: expected {exp_gap}, got {gap}"
    print("  [PASS] 3x3 positive-trace witness (tr(H)=2>0): tr(D_k) = -40, -616, -7056, -72336 (k=5,7,9,11)")

    # 1e. Empirical 3x3 complex GUE failure rate conditioned on tr(A + B) >= 0 (N = 20,000, seed = 2026)
    rng = np.random.default_rng(2026)
    target_n = 20000
    valid = 0
    fail_k5 = 0
    fail_k7 = 0
    while valid < target_n:
        G1 = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        G2 = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        A = (G1 + G1.conj().T) / 2
        B = (G2 + G2.conj().T) / 2
        H = A + B
        if np.trace(H).real < 0:
            continue
        valid += 1
        Ap = [np.eye(3, dtype=complex)]
        Bp = [np.eye(3, dtype=complex)]
        for _ in range(7):
            Ap.append(Ap[-1] @ A)
            Bp.append(Bp[-1] @ B)
        for k in (5, 7):
            Rk = sum(comb(k, p) * 0.5 * (Ap[p] @ Bp[k - p] + Bp[k - p] @ Ap[p]) for p in range(k + 1))
            Hk = np.linalg.matrix_power(H, k)
            eH = np.sort(np.linalg.eigvalsh(Hk))[::-1]
            eR = np.sort(np.linalg.eigvalsh(Rk))[::-1]
            wm_fail = any(np.sum(eR[: r + 1]) - np.sum(eH[: r + 1]) < -1e-9 for r in range(3))
            if k == 5:
                fail_k5 += int(wm_fail)
            else:
                fail_k7 += int(wm_fail)
    assert fail_k5 == 3634 and fail_k7 == 3097, f"Unexpected counts: k5={fail_k5}, k7={fail_k7}"
    print(
        f"  [PASS] 3x3 GUE conditioned on tr(A+B)>=0 (N=20,000, seed=2026): "
        f"k=5 fails {fail_k5}/20000 (18.17%), k=7 fails {fail_k7}/20000 (15.485%)"
    )


def check_2_f_fourth_separation() -> None:
    print("=== Check 2: Example 4 (f^(4) > 0 Pauli Separation) ===")
    Az = sp.Matrix([[1, 0], [0, -1]])
    Bx = sp.Matrix([[0, 1], [1, 0]])
    H = Az + Bx
    fH = H**3 - 10 * H + sp.Rational(1, 100) * H**4
    Rf = (
        symm_binomial_op(Az, Bx, 3)
        - 10 * symm_binomial_op(Az, Bx, 1)
        + sp.Rational(1, 100) * symm_binomial_op(Az, Bx, 4)
    )
    assert sp.simplify(fH.trace() - sp.Rational(2, 25)) == 0
    assert sp.simplify(Rf.trace() - sp.Rational(4, 25)) == 0
    sqrt2 = flint.arb(2).sqrt()
    lam1_fH = flint.arb(1) / 25 + flint.arb(8) * sqrt2
    lam1_Rf = flint.arb(2) / 25 + flint.arb(6) * sqrt2
    e_fH = acb_mat_herm_eigs(sp_mat_to_acb(fH))
    e_Rf = acb_mat_herm_eigs(sp_mat_to_acb(Rf))
    tol = flint.arb("1e-50")
    assert abs(e_fH[0] - lam1_fH) < tol
    assert abs(e_Rf[0] - lam1_Rf) < tol
    assert e_Rf[0] < e_fH[0]
    assert abs(lam1_Rf - flint.arb("8.565281")) < flint.arb("1e-5")
    assert abs(lam1_fH - flint.arb("11.353708")) < flint.arb("1e-5")
    # Shifted SPD version: A' = 2I + sigma_z > 0, B' = 2I + sigma_x > 0, g(x) = f(x - 4)
    Ap = 2 * sp.eye(2) + Az
    Bp = 2 * sp.eye(2) + Bx
    Hp = Ap + Bp
    x = sp.Symbol("x")
    g_poly = sp.Poly(sp.expand((x - 4) ** 3 - 10 * (x - 4) + sp.Rational(1, 100) * (x - 4) ** 4), x)
    gH = sum((c * Hp**k for (k,), c in g_poly.terms()), sp.zeros(2))
    Rg = sum((c * symm_binomial_op(Ap, Bp, k) for (k,), c in g_poly.terms()), sp.zeros(2))
    assert sp.simplify(gH - fH) == sp.zeros(2) and sp.simplify(Rg - Rf) == sp.zeros(2)
    print(
        f"  [PASS] Pauli separation (and shifted SPD version): tr(f(H))=2/25 < 4/25=tr(R_f), yet "
        f"lam_1(R_f)={lam1_Rf.str(10)} < {lam1_fH.str(10)}=lam_1(f(H))"
    )


def check_3_tridiagonal_mechanism_and_spd_obstruction() -> None:
    print("=== Check 3: Lemma 6, Theorem 2 & Table 1 (3x3 SPD Obstruction, k = 3..10) ===")
    # 3a. Symbolic tridiagonal degenerate-top identity (Lemma 6)
    h1, h3, a11, a22, a33, a, b = sp.symbols("h1 h3 a11 a22 a33 a b")
    H_sym = sp.diag(h1, h1, h3)
    A_sym = sp.Matrix([[a11, a, 0], [a, a22, b], [0, b, a33]])
    B_sym = H_sym - A_sym
    d5_sym = sp.expand((symm_binomial_op(A_sym, B_sym, 5) - H_sym**5)[0, 0])
    d6_sym = sp.expand((symm_binomial_op(A_sym, B_sym, 6) - H_sym**6)[0, 0])
    assert sp.simplify(d5_sym - (-6 * a**2 * b**2 * (h1 - h3))) == 0
    assert sp.simplify(d6_sym - (-2 * a**2 * b**2 * (h1 - h3) * (13 * h1 + 5 * h3))) == 0
    # Unperturbed specialization (h1=6, h3=2, a11=a22=3, a33=1, a=b=1) cited in Proof of Theorem 2
    sub_unpert = {h1: 6, h3: 2, a11: 3, a22: 3, a33: 1, a: 1, b: 1}
    assert d5_sym.subs(sub_unpert) == -24 and d6_sym.subs(sub_unpert) == -704
    print("  [PASS] Lemma 6 symbolic identities & unperturbed values: (D_5)_11 = -24, (D_6)_11 = -704")

    # 3b. Theorem 2 SPD witness and Table 1 (k = 3..10)
    A3 = sp.Matrix([[3, 1, 0], [1, 3, 1], [0, 1, 1]])
    B3 = sp.Matrix([[3, -1, 0], [-1, sp.Rational(149, 50), -1], [0, -1, 1]])
    H3 = A3 + B3
    assert H3 == sp.diag(6, sp.Rational(299, 50), 2)
    assert [A3[:k, :k].det() for k in (1, 2, 3)] == [3, 8, 5]
    assert [B3[:k, :k].det() for k in (1, 2, 3)] == [3, sp.Rational(397, 50), sp.Rational(247, 50)]
    E1 = sp.Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])

    expected_e1 = {
        3: sp.Rational(1, 25),
        4: sp.Rational(2397, 2500),
        5: sp.Rational(-145562, 15625),
        6: sp.Rational(-649928561, 1250000),
        7: sp.Rational(-1625419005247, 156250000),
        8: sp.Rational(-2370829187400607, 15625000000),
        9: sp.Rational(-365728044127274723, 195312500000),
        10: sp.Rational(-813275056014773766009, 39062500000000),
    }
    expected_table1_delta = {
        4: ("31.681600", "5e-7"),
        5: ("632.055920", "5e-7"),
        6: ("7974.227363", "5e-7"),
        7: ("81839.36400", "5e-6"),
        8: ("748240.6659", "5e-5"),
        9: ("6367440.98", "5e-3"),
        10: ("51692192.3", "5e-2"),
    }

    for k in range(3, 11):
        Rk = symm_binomial_op(A3, B3, k)
        Dk = Rk - H3**k
        e1_val = sp.simplify((E1 * Dk).trace())
        assert e1_val == expected_e1[k], f"k={k}: expected {expected_e1[k]}, got {e1_val}"
        if k <= 4:
            assert e1_val > 0
        else:
            assert e1_val < 0
        eH = acb_mat_herm_eigs(sp_mat_to_acb(H3**k))
        eR = acb_mat_herm_eigs(sp_mat_to_acb(Rk))
        sH, sR = flint.arb(0), flint.arb(0)
        gaps = []
        for r in range(3):
            sH += eH[r]
            sR += eR[r]
            gaps.append(sR - sH)
        if k == 3:
            # At k = 3, r = 1, 2 gaps are strictly positive and r = 3 trace gap is exact 0.
            assert sp.simplify(Dk.trace()) == 0
            assert gaps[0] > flint.arb("0.60")
            assert gaps[1] > flint.arb("1.00")
            assert abs(gaps[2]) < flint.arb("1e-50")
            min_str = "0 (exact trace eq.)"
        else:
            printed_str, half_ulp_str = expected_table1_delta[k]
            printed_arb = flint.arb(printed_str)
            half_ulp = flint.arb(half_ulp_str)
            min_gap = min(gaps, key=lambda g: float(g.mid()))
            assert min_gap > flint.arb(0)
            for g in gaps:
                assert g >= min_gap - flint.arb("1e-40")
            assert abs(min_gap - printed_arb) < half_ulp, (
                f"k={k}: Table 1 Delta_k mismatch: got {min_gap.str(16)}, printed {printed_str}"
            )
            min_str = min_gap.str(14)
        e1_arb = flint.arb(int(e1_val.p)) / flint.arb(int(e1_val.q))
        print(f"  [PASS] k={k:2d}: tr(E1 D_k) = {e1_arb.str(14):>20s}, min weak-maj margin = {min_str}")


def main() -> None:
    check_1_d2_and_d3_classification()
    check_2_f_fourth_separation()
    check_3_tridiagonal_mechanism_and_spd_obstruction()
    print("\nALL FLINT/ARB (60-DIGIT) AND EXACT SYMPY CHECKS PASSED.")


if __name__ == "__main__":
    main()
