#!/usr/bin/env python3
"""Stage 1: Independent Pure-Stdlib Verifier for mo-460923 (OMA.disproof).

Zero external dependencies (Python standard library only). Independently verifies:
  1. Static Lean 4 hygiene, cryptographic SHA-256 digests, line/byte/declaration counts,
     and absence of forbidden tokens (sorry, admit, axiom, native_decide, unsafe, etc.).
  2. Exact rational matrix algebra (fractions.Fraction) for A = [[1, 1], [0, 1]] and
     M = diag(6/5, 5/6), checking B1 = I^{-1}(A I A^T), B2 = M^{-1}(A M A^T), traces,
     determinants, and exact characteristic polynomial factorizations.
  3. 60-digit arbitrary-precision Decimal certification of the eigenvalues, symmetric-space
     geodesic distances d(I, A I A^T) = sqrt(2)*ln(phi) and d(M, A M A^T) = sqrt(2)*ln(3/2),
     strict inequality gap, and upper half-plane hyperbolic correspondence
     d(M_y, A M_y A^T) = (1/sqrt(2)) * d_{H^2}(iy, 1+iy) = sqrt(2) * arsinh(1/(2y)).
  4. Rational-eigenvalue family scan along M_y = diag(y, 1/y), confirming that
     (p, q) = (3, 2) -> y = 6/5, lambda_+ = 9/4 is the unique minimal-denominator
     rational-eigenvalue counterexample.
  5. General-dimension embeddings (n = 2, 3, 4) and complete SL_2(R) isometry-class
     verification (parabolic, non-normal hyperbolic, non-normal elliptic, and normal).
"""
from datetime import datetime, timezone
from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import json
import os
import re
import sys
import time


# ---------- Exact Rational 2x2 / nxn Matrix Helpers ----------

def mat_mul_frac(X, Y):
    n = len(X)
    return [
        [sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_transpose(X):
    n = len(X)
    return [[X[j][i] for j in range(n)] for i in range(n)]


def mat_det_2x2(X):
    return X[0][0] * X[1][1] - X[0][1] * X[1][0]


def mat_trace(X):
    return sum(X[i][i] for i in range(len(X)))


def mat_inv_2x2(X):
    d = mat_det_2x2(X)
    assert d != 0, "Singular 2x2 matrix"
    return [
        [X[1][1] / d, -X[0][1] / d],
        [-X[1][0] / d, X[0][0] / d],
    ]


def is_posdef_2x2(M):
    return M[0][1] == M[1][0] and M[0][0] > 0 and mat_det_2x2(M) > 0


def mat_to_str(X):
    return [[str(v) for v in row] for row in X]


# ---------- Arbitrary-Precision Decimal Helpers ----------

def dec_ln(x: Decimal) -> Decimal:
    return x.ln()


def dec_arsinh(x: Decimal) -> Decimal:
    return (x + (x * x + Decimal(1)).sqrt()).ln()


def dec_distance_2x2_from_trace_det1(tr: Decimal) -> tuple[Decimal, Decimal, Decimal]:
    """For a 2x2 matrix with det = 1 and real positive eigenvalues (tr >= 2),
    returns (lambda_max, lambda_min, distance) using 80-digit Decimal arithmetic."""
    disc = tr * tr - Decimal(4)
    if disc < 0 and disc > Decimal("-1e-70"):
        disc = Decimal(0)
    assert disc >= 0, f"Negative discriminant: {disc}"
    sd = disc.sqrt()
    lam1 = (tr + sd) / Decimal(2)
    lam2 = (tr - sd) / Decimal(2)
    ln1 = dec_ln(lam1)
    ln2 = dec_ln(lam2)
    dist = (ln1 * ln1 + ln2 * ln2).sqrt() / Decimal(2)
    return lam1, lam2, dist


def fmt_dec(x: Decimal, digits: int = 60) -> str:
    q = Decimal(10) ** (-digits)
    return str(x.quantize(q))


# ---------- Static Lean 4 Hygiene Audit ----------

def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def audit_lean_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_bytes = open(proof_path, "rb").read()
    stmt_bytes = open(stmt_path, "rb").read()
    proof_src = proof_bytes.decode("utf-8")
    stmt_src = stmt_bytes.decode("utf-8")

    proof_code = strip_lean_comments(proof_src)
    forbidden_tokens = [
        "sorry", "admit", "axiom", "native_decide", "unsafe",
        "implemented_by", "extern", "partial", "Lean.ofReduceBool",
    ]
    forbidden_hits = {}
    for tok in forbidden_tokens:
        matches = re.findall(rf"\b{re.escape(tok)}\b", proof_code)
        if matches:
            forbidden_hits[tok] = len(matches)

    theorems = re.findall(r"(?m)^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.'`]+)", proof_code)
    defs = re.findall(r"(?m)^\s*(?:private\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.'`]+)", proof_code)
    haves = re.findall(r"(?m)^\s*have\s+([A-Za-z0-9_₁₂]+)\s*:", proof_code)
    sets = re.findall(r"(?m)^\s*set\s+([A-Za-z0-9_₁₂]+)\s*:", proof_code)
    lets = re.findall(r"(?m)^\s*let\s+([A-Za-z0-9_₁₂]+)\s*:", proof_code)

    target_sig_ok = "theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main)" in proof_code
    assert target_sig_ok, "Target signature OMA.disproof missing!"
    assert len(forbidden_hits) == 0, f"Forbidden tokens found: {forbidden_hits}"

    return {
        "proof_sha256": hashlib.sha256(proof_bytes).hexdigest(),
        "statement_sha256": hashlib.sha256(stmt_bytes).hexdigest(),
        "proof_lines": len(proof_src.splitlines()),
        "proof_bytes": len(proof_bytes),
        "statement_lines": len(stmt_src.splitlines()),
        "statement_bytes": len(stmt_bytes),
        "theorem_and_lemma_count": len(theorems),
        "theorem_names": theorems,
        "definition_and_structure_count": len(defs),
        "definition_names": defs,
        "internal_let_bindings": lets,
        "internal_set_bindings": sets,
        "internal_have_steps": haves,
        "internal_have_count": len(haves),
        "target_signature_verified": target_sig_ok,
        "forbidden_token_hits": forbidden_hits,
        "hygiene_pass": len(forbidden_hits) == 0 and target_sig_ok,
    }


# ---------- Core Counterexample Verification ----------

def verify_lean_counterexample() -> dict:
    getcontext().prec = 80

    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    A = [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]
    M = [[Fraction(6, 5), Fraction(0)], [Fraction(0), Fraction(5, 6)]]

    det_A = mat_det_2x2(A)
    det_M = mat_det_2x2(M)
    assert det_A == 1
    assert det_M == 1
    assert is_posdef_2x2(M)

    # Check A is non-normal: A A^T != A^T A
    AT = mat_transpose(A)
    AAT = mat_mul_frac(A, AT)
    ATA = mat_mul_frac(AT, A)
    assert AAT != ATA

    # B1 = I^{-1} * (A * I * A^T)
    B1 = mat_mul_frac(mat_inv_2x2(I2), mat_mul_frac(mat_mul_frac(A, I2), AT))
    assert B1 == [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(1)]]
    tr_B1 = mat_trace(B1)
    det_B1 = mat_det_2x2(B1)
    assert tr_B1 == 3 and det_B1 == 1

    # B2 = M^{-1} * (A * M * A^T)
    Minv = mat_inv_2x2(M)
    assert Minv == [[Fraction(5, 6), Fraction(0)], [Fraction(0), Fraction(6, 5)]]
    AMAT = mat_mul_frac(mat_mul_frac(A, M), AT)
    assert AMAT == [[Fraction(61, 30), Fraction(5, 6)], [Fraction(5, 6), Fraction(5, 6)]]
    B2 = mat_mul_frac(Minv, AMAT)
    assert B2 == [[Fraction(61, 36), Fraction(25, 36)], [Fraction(1), Fraction(1)]]
    tr_B2 = mat_trace(B2)
    det_B2 = mat_det_2x2(B2)
    assert tr_B2 == Fraction(97, 36) and det_B2 == 1

    # Exact rational factorization of charpoly(B2): X^2 - (97/36)X + 1 = (X - 9/4)(X - 4/9)
    s1_frac = Fraction(9, 4)
    s2_frac = Fraction(4, 9)
    assert s1_frac + s2_frac == tr_B2
    assert s1_frac * s2_frac == det_B2
    # Exact algebraic witness for 9/4 < (3 + sqrt(5))/2:
    # 9/4 < (3 + sqrt(5))/2  <=>  3/2 < sqrt(5)  <=>  9/4 < 5  (excess 11/4)
    alg_gap = Fraction(5) - Fraction(3, 2) ** 2
    assert alg_gap == Fraction(11, 4) and alg_gap > 0

    # 60-digit Decimal certification
    sqrt2 = Decimal(2).sqrt()
    sqrt5 = Decimal(5).sqrt()
    phi = (Decimal(1) + sqrt5) / Decimal(2)

    r1 = (Decimal(3) + sqrt5) / Decimal(2)
    r2 = (Decimal(3) - sqrt5) / Decimal(2)
    assert abs(r1 - phi * phi) < Decimal("1e-75")
    assert abs(r1 + r2 - Decimal(3)) < Decimal("1e-75")
    assert abs(r1 * r2 - Decimal(1)) < Decimal("1e-75")

    s1 = Decimal(9) / Decimal(4)
    s2 = Decimal(4) / Decimal(9)

    lam1_B1, lam2_B1, d1 = dec_distance_2x2_from_trace_det1(Decimal(3))
    lam1_B2, lam2_B2, d2 = dec_distance_2x2_from_trace_det1(Decimal(97) / Decimal(36))

    assert abs(lam1_B1 - r1) < Decimal("1e-75")
    assert abs(lam2_B1 - r2) < Decimal("1e-75")
    assert abs(lam1_B2 - s1) < Decimal("1e-75")
    assert abs(lam2_B2 - s2) < Decimal("1e-75")

    # Closed forms: d1 = sqrt(2) * ln(phi), d2 = sqrt(2) * ln(3/2)
    d1_closed = sqrt2 * dec_ln(phi)
    d2_closed = sqrt2 * dec_ln(Decimal(3) / Decimal(2))
    assert abs(d1 - d1_closed) < Decimal("1e-75")
    assert abs(d2 - d2_closed) < Decimal("1e-75")

    # Hyperbolic upper half-plane cross-check: d(M_y, A M_y A^T) = sqrt(2) * arsinh(1 / (2y))
    d1_hyp = sqrt2 * dec_arsinh(Decimal(1) / Decimal(2))
    d2_hyp = sqrt2 * dec_arsinh(Decimal(5) / Decimal(12))
    assert abs(d1 - d1_hyp) < Decimal("1e-75")
    assert abs(d2 - d2_hyp) < Decimal("1e-75")

    # Strict inequality and relative drop
    assert d2 < d1
    diff = d1 - d2
    ratio = d2 / d1
    pct_reduction = (Decimal(1) - ratio) * Decimal(100)

    return {
        "matrix_A": mat_to_str(A),
        "matrix_M": mat_to_str(M),
        "det_A": str(det_A),
        "det_M": str(det_M),
        "M_positive_definite": True,
        "A_is_normal": False,
        "B1_exact": mat_to_str(B1),
        "B1_trace": str(tr_B1),
        "B1_det": str(det_B1),
        "B1_charpoly": "X^2 - 3*X + 1",
        "B1_eigenvalues_exact": ["(3 + sqrt(5))/2", "(3 - sqrt(5))/2"],
        "B1_r1_60d": fmt_dec(r1, 60),
        "B1_r2_60d": fmt_dec(r2, 60),
        "B2_exact": mat_to_str(B2),
        "AMAT_exact": mat_to_str(AMAT),
        "B2_trace": str(tr_B2),
        "B2_det": str(det_B2),
        "B2_charpoly": "X^2 - (97/36)*X + 1 = (X - 9/4)*(X - 4/9)",
        "B2_eigenvalues_exact": [str(s1_frac), str(s2_frac)],
        "algebraic_witness_5_minus_9_over_4": str(alg_gap),
        "d_I_AIAT_closed_form": "sqrt(2) * ln((1 + sqrt(5))/2) = (1/sqrt(2)) * ln((3 + sqrt(5))/2)",
        "d_M_AMAT_closed_form": "sqrt(2) * ln(3/2) = (1/sqrt(2)) * ln(9/4)",
        "d_I_AIAT_60d": fmt_dec(d1, 60),
        "d_M_AMAT_60d": fmt_dec(d2, 60),
        "gap_d1_minus_d2_60d": fmt_dec(diff, 60),
        "ratio_d2_over_d1_60d": fmt_dec(ratio, 60),
        "percent_reduction_6d": fmt_dec(pct_reduction, 6),
        "hyperbolic_cross_check_max_err": str(max(abs(d1 - d1_hyp), abs(d2 - d2_hyp))),
        "strict_inequality_verified": bool(d2 < d1),
    }


# ---------- Rational-Eigenvalue Family & Vertical Geodesic Profile ----------

def verify_rational_family_and_profile() -> dict:
    getcontext().prec = 80
    sqrt2 = Decimal(2).sqrt()
    sqrt5 = Decimal(5).sqrt()
    phi = (Decimal(1) + sqrt5) / Decimal(2)

    # Scan all coprime integer pairs (p, q) with 1 <= q < p <= 20 such that
    # y = p*q / (p^2 - q^2) > 1 (equivalently 1 < p/q < phi).
    # For each such pair, M_y = diag(y, 1/y) gives B(y) with rational eigenvalues
    # (p/q)^2 and (q/p)^2 and strict inequality d(M_y, A M_y A^T) < d(I, A I A^T).
    from math import gcd
    rational_witnesses = []
    for p in range(2, 21):
        for q in range(1, p):
            if gcd(p, q) != 1:
                continue
            y = Fraction(p * q, p * p - q * q)
            if y > 1:
                lam_plus = Fraction(p * p, q * q)
                lam_minus = Fraction(q * q, p * p)
                tr = lam_plus + lam_minus
                assert tr == Fraction(2) + Fraction(1) / (y * y)
                d_val = sqrt2 * dec_ln(Decimal(p) / Decimal(q))
                rational_witnesses.append({
                    "p": p,
                    "q": q,
                    "y_exact": str(y),
                    "y_denominator": y.denominator,
                    "y_numerator": y.numerator,
                    "lambda_plus": str(lam_plus),
                    "lambda_minus": str(lam_minus),
                    "trace": str(tr),
                    "distance_12d": fmt_dec(d_val, 12),
                })

    rational_witnesses.sort(key=lambda w: (w["y_denominator"], w["y_numerator"], w["p"]))
    minimal = rational_witnesses[0]
    assert minimal["p"] == 3 and minimal["q"] == 2 and minimal["y_exact"] == "6/5"
    # Verify uniqueness of minimal y_denominator = 5
    min_denom_count = sum(1 for w in rational_witnesses if w["y_denominator"] == minimal["y_denominator"])
    assert min_denom_count == 1

    # Profile along vertical geodesic M_y = diag(y, 1/y)
    sample_ys = [
        Fraction(1, 2), Fraction(2, 3), Fraction(4, 5), Fraction(1, 1),
        Fraction(6, 5), Fraction(3, 2), Fraction(2, 1), Fraction(3, 1),
        Fraction(5, 1), Fraction(10, 1), Fraction(100, 1),
    ]
    profile = []
    prev_d = None
    for y in sample_ys:
        tr = Fraction(2) + Fraction(1) / (y * y)
        y_dec = Decimal(y.numerator) / Decimal(y.denominator)
        tr_dec = Decimal(tr.numerator) / Decimal(tr.denominator)
        lam1, lam2, d_mat = dec_distance_2x2_from_trace_det1(tr_dec)
        d_hyp = sqrt2 * dec_arsinh(Decimal(1) / (Decimal(2) * y_dec))
        assert abs(d_mat - d_hyp) < Decimal("1e-70")
        if prev_d is not None:
            assert d_mat < prev_d, "Displacement along vertical geodesic must be strictly decreasing!"
        prev_d = d_mat
        profile.append({
            "y": str(y),
            "trace_B": str(tr),
            "lambda_max_12d": fmt_dec(lam1, 12),
            "d_X2_12d": fmt_dec(d_mat, 12),
            "d_H2_12d": fmt_dec(d_mat * sqrt2, 12),
        })

    return {
        "scan_bound_p_max": 20,
        "rational_witness_count": len(rational_witnesses),
        "minimal_denominator_witness": minimal,
        "minimal_denominator_unique": min_denom_count == 1,
        "smallest_6_rational_witnesses": rational_witnesses[:6],
        "vertical_geodesic_profile": profile,
        "strictly_decreasing_verified": True,
        "infimum_translation_length": "0",
    }


# ---------- General Dimension & Isometry Classification Verification ----------

def verify_dimensions_and_classes() -> dict:
    getcontext().prec = 80
    sqrt2 = Decimal(2).sqrt()
    phi = (Decimal(1) + Decimal(5).sqrt()) / Decimal(2)
    d1_ref = sqrt2 * dec_ln(phi)
    d2_ref = sqrt2 * dec_ln(Decimal(3) / Decimal(2))

    # 1. Block-diagonal embedding into SL_n(R) for n = 2, 3, 4
    A2 = [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]
    M2 = [[Fraction(6, 5), Fraction(0)], [Fraction(0), Fraction(5, 6)]]
    dim_checks = []
    for n in (2, 3, 4):
        An = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        Mn = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        In = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        Minv = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for i in range(2):
            for j in range(2):
                An[i][j] = A2[i][j]
                Mn[i][j] = M2[i][j]
        Minv[0][0], Minv[1][1] = Fraction(5, 6), Fraction(6, 5)
        B1n = mat_mul_frac(An, mat_transpose(An))
        B2n = mat_mul_frac(Minv, mat_mul_frac(mat_mul_frac(An, Mn), mat_transpose(An)))
        # Verify block structure: bottom-right (n-2)x(n-2) is I_{n-2}, off-diagonal blocks are 0
        for i in range(n):
            for j in range(n):
                if i >= 2 or j >= 2:
                    expected = Fraction(1 if i == j else 0)
                    assert B1n[i][j] == expected and B2n[i][j] == expected
        dim_checks.append({
            "n": n,
            "trace_B1": str(mat_trace(B1n)),
            "trace_B2": str(mat_trace(B2n)),
            "extra_unit_eigenvalues": n - 2,
            "d_I_12d": fmt_dec(d1_ref, 12),
            "d_M_12d": fmt_dec(d2_ref, 12),
            "verified": True,
        })

    # 2. All 3 non-normal SL_2(R) isometry classes + 1 normal control
    # (a) Non-normal hyperbolic: A_h = [[2, 1], [0, 1/2]], eigenvalues {2, 1/2}
    #     Conjugated to diag(2, 1/2) by g = [[1, -2/3], [0, 1]], so M_* = g g^T = [[13/9, -2/3], [-2/3, 1]]
    Ah = [[Fraction(2), Fraction(1)], [Fraction(0), Fraction(1, 2)]]
    gh = [[Fraction(1), Fraction(-2, 3)], [Fraction(0), Fraction(1)]]
    Mh = mat_mul_frac(gh, mat_transpose(gh))
    assert mat_det_2x2(Ah) == 1 and mat_det_2x2(Mh) == 1 and is_posdef_2x2(Mh)
    Bh1 = mat_mul_frac(Ah, mat_transpose(Ah))
    Bh2 = mat_mul_frac(mat_inv_2x2(Mh), mat_mul_frac(mat_mul_frac(Ah, Mh), mat_transpose(Ah)))
    tr_Bh1, tr_Bh2 = mat_trace(Bh1), mat_trace(Bh2)
    assert tr_Bh1 == Fraction(21, 4) and tr_Bh2 == Fraction(17, 4)
    _, _, dh1 = dec_distance_2x2_from_trace_det1(Decimal(21) / Decimal(4))
    _, _, dh2 = dec_distance_2x2_from_trace_det1(Decimal(17) / Decimal(4))
    ell_h = sqrt2 * dec_ln(Decimal(2))
    assert abs(dh2 - ell_h) < Decimal("1e-70") and dh2 < dh1

    # (b) Non-normal elliptic: A_e = [[0, -4], [1/4, 0]] = g R_{pi/2} g^{-1}, g = diag(2, 1/2)
    #     Fixes M_* = diag(4, 1/4) -> d(M_*, A_e M_* A_e^T) = 0, while d(I, A_e I A_e^T) = 2*sqrt(2)*ln(2)
    Ae = [[Fraction(0), Fraction(-4)], [Fraction(1, 4), Fraction(0)]]
    Me = [[Fraction(4), Fraction(0)], [Fraction(0), Fraction(1, 4)]]
    assert mat_det_2x2(Ae) == 1 and mat_det_2x2(Me) == 1 and is_posdef_2x2(Me)
    Be1 = mat_mul_frac(Ae, mat_transpose(Ae))
    Be2 = mat_mul_frac(mat_inv_2x2(Me), mat_mul_frac(mat_mul_frac(Ae, Me), mat_transpose(Ae)))
    assert Be1 == [[Fraction(16), Fraction(0)], [Fraction(0), Fraction(1, 16)]]
    assert Be2 == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    _, _, de1 = dec_distance_2x2_from_trace_det1(Decimal(257) / Decimal(16))
    de2 = Decimal(0)
    assert abs(de1 - Decimal(2) * sqrt2 * dec_ln(Decimal(2))) < Decimal("1e-70") and de2 < de1

    # (c) Normal hyperbolic control: A_n = diag(2, 1/2), d(I, A_n I A_n^T) = sqrt(2)*ln(2) = ell(A_n)
    #     For any M = [[a, b], [b, c]] in X_2 (ac - b^2 = 1), tr(M^{-1} A_n M A_n^T) = 17/4 + (9/4)*b^2 >= 17/4!
    Anorm = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1, 2)]]
    test_Ms = [
        [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]],
        [[Fraction(6, 5), Fraction(0)], [Fraction(0), Fraction(5, 6)]],
        [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(1)]],
        [[Fraction(5, 2), Fraction(2)], [Fraction(2), Fraction(2)]],
    ]
    normal_min_ok = True
    for Mt in test_Ms:
        assert is_posdef_2x2(Mt) and mat_det_2x2(Mt) == 1
        Bt = mat_mul_frac(mat_inv_2x2(Mt), mat_mul_frac(mat_mul_frac(Anorm, Mt), mat_transpose(Anorm)))
        tr_t = mat_trace(Bt)
        expected_tr = Fraction(17, 4) + Fraction(9, 4) * (Mt[0][1] ** 2)
        assert tr_t == expected_tr and tr_t >= Fraction(17, 4)
        if tr_t < Fraction(17, 4):
            normal_min_ok = False

    return {
        "higher_dimension_embeddings": dim_checks,
        "sl2_isometry_classes": {
            "non_normal_hyperbolic": {
                "A": mat_to_str(Ah),
                "M_axis": mat_to_str(Mh),
                "trace_at_I": str(tr_Bh1),
                "trace_at_M": str(tr_Bh2),
                "d_at_I_12d": fmt_dec(dh1, 12),
                "d_at_M_12d": fmt_dec(dh2, 12),
                "translation_length_12d": fmt_dec(ell_h, 12),
                "violates_conjecture": True,
            },
            "non_normal_elliptic": {
                "A": mat_to_str(Ae),
                "M_fixed": mat_to_str(Me),
                "trace_at_I": "257/16",
                "trace_at_M": "2",
                "d_at_I_12d": fmt_dec(de1, 12),
                "d_at_M_12d": "0.000000000000",
                "translation_length_12d": "0.000000000000",
                "violates_conjecture": True,
            },
            "normal_hyperbolic_control": {
                "A": mat_to_str(Anorm),
                "trace_formula": "17/4 + (9/4)*b^2",
                "d_at_I_12d": fmt_dec(ell_h, 12),
                "identity_minimizes_all_tested": normal_min_ok,
            },
        },
    }


def main():
    t0 = time.perf_counter()
    if len(sys.argv) < 4:
        print("Usage: 01_verify_artifact.py <proof.lean> <stmt.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]

    hygiene = audit_lean_hygiene(proof_path, stmt_path)
    ce = verify_lean_counterexample()
    family = verify_rational_family_and_profile()
    dims = verify_dimensions_and_classes()
    elapsed = round(time.perf_counter() - t0, 4)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-460923",
        "target_declaration": "OMA.disproof",
        "upstream_statement": "OMA.S_mo_460923.main",
        "elapsed_seconds": elapsed,
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "counterexample_verification": ce,
        "rational_family_and_geodesic_profile": family,
        "higher_dimensions_and_isometry_classes": dims,
        "overall_pass": bool(hygiene["hygiene_pass"] and ce["strict_inequality_verified"]),
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(f"[STAGE 1 OK] Verified mo-460923 in {elapsed}s -> {out_path}")
    print(f"  Proof SHA-256: {hygiene['proof_sha256']} ({hygiene['proof_lines']} lines, {hygiene['proof_bytes']} bytes)")
    print(f"  d(I, A I A^T) = {ce['d_I_AIAT_60d'][:24]}...")
    print(f"  d(M, A M A^T) = {ce['d_M_AMAT_60d'][:24]}...")
    print(f"  Reduction     = {ce['percent_reduction_6d']}%")
    print(f"  Rational witnesses (p<=20): {family['rational_witness_count']}, unique minimal denom: y={family['minimal_denominator_witness']['y_exact']}")


if __name__ == "__main__":
    main()
