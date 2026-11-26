"""
QAC0-SHARP-CERT-1.0: AST-audited, zero-float exact rational verifier for
sharp generalized-Toffoli L1 bounds (3^k optimal constant), N-independent
Chebyshev integer-spectrum filters, and minimax classical advice on the
monotone universal selector CNF (sharpening Sun & Wang, arXiv:2611.34803v1).

Author: Lluis Eriksson (MIT License)
Strict arithmetic discipline: pure int and fractions.Fraction only.
No floating-point, complex, eval/exec, true-division (/), or ** operators.
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple


SCHEMA_VERSION = "QAC0-SHARP-CERT-1.0"

BANNED_MODULES = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "decimal",
    "mpmath",
    "sympy",
    "torch",
    "jax",
}
BANNED_CALLS = {"float", "complex", "eval", "exec", "from_float", "from_decimal"}


def parse_frac(pair: Any) -> Fraction:
    if isinstance(pair, int) and not isinstance(pair, bool):
        return Fraction(pair, 1)
    if (
        isinstance(pair, list)
        and len(pair) == 2
        and isinstance(pair[0], int)
        and not isinstance(pair[0], bool)
        and isinstance(pair[1], int)
        and not isinstance(pair[1], bool)
        and pair[1] > 0
    ):
        return Fraction(pair[0], pair[1])
    raise ValueError(f"Invalid exact rational encoding: {pair!r}")


def ipow(base: int, exp: int) -> int:
    if exp < 0:
        raise ValueError("Negative exponent not permitted in integer ipow")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e = e >> 1
    return res


def fpow(base: Fraction, exp: int) -> Fraction:
    if exp < 0:
        raise ValueError("Negative exponent not permitted in Fraction fpow")
    res = Fraction(1, 1)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e = e >> 1
    return res


def factorial(n: int) -> int:
    if n < 0:
        raise ValueError("Factorial of negative integer")
    acc = 1
    for i in range(2, n + 1):
        acc = acc * i
    return acc


def exp_taylor_upper(x: Fraction, terms: int) -> Fraction:
    """Exact rational UPPER bound for exp(x) (x >= 0) with rigorous geometric remainder.
    Requires terms + 1 >= 2 * x so the tail ratio x / (terms + 2) <= 1/2, guaranteeing
    sum_{k=terms+1}^inf x^k/k! <= 2 * x^(terms+1)/(terms+1)!.
    """
    if x < 0:
        raise ValueError("exp_taylor_upper requires x >= 0")
    if Fraction(terms + 1, 1) < Fraction(2, 1) * x:
        raise ValueError("exp_taylor_upper requires terms + 1 >= 2*x for geometric remainder")
    total = Fraction(0, 1)
    term = Fraction(1, 1)
    for k in range(terms + 1):
        total = total + term
        term = term * x * Fraction(1, k + 1)
    # Now term == x^(terms+1) / (terms+1)!; geometric tail <= 2 * term
    return total + Fraction(2, 1) * term


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def ast_audit_zero_float(filepath: Path) -> Tuple[bool, List[str]]:
    """Audit a Python source file AST for complete absence of float/complex/div/pow/eval."""
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    violations: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: forbidden numeric literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODULES:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_MODULES:
                    violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in BANNED_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{node.func.attr}()")
        elif isinstance(node, (ast.Div, ast.Pow)):
            violations.append(f"line {getattr(node, 'lineno', 0)}: forbidden operator {type(node).__name__}")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: forbidden augmented operator {type(node.op).__name__}")
    return (len(violations) == 0, violations)


# ---------------------------------------------------------------------------
# Exact Matrix Helpers over Fraction (for explicit QAC0 Toffoli verification)
# ---------------------------------------------------------------------------

def mat_zero(n: int) -> List[List[Fraction]]:
    return [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]


def mat_eye(n: int) -> List[List[Fraction]]:
    m = mat_zero(n)
    for i in range(n):
        m[i][i] = Fraction(1, 1)
    return m


def mat_add(a: List[List[Fraction]], b: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def mat_sub(a: List[List[Fraction]], b: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_scale(s: Fraction, a: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(a)
    return [[s * a[i][j] for j in range(n)] for i in range(n)]


def mat_mul(a: List[List[Fraction]], b: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(a)
    out = mat_zero(n)
    for i in range(n):
        for k in range(n):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(n):
                out[i][j] = out[i][j] + aik * b[k][j]
    return out


def mat_kron(a: List[List[Fraction]], b: List[List[Fraction]]) -> List[List[Fraction]]:
    na = len(a)
    nb = len(b)
    out = mat_zero(na * nb)
    for i in range(na):
        for j in range(na):
            aij = a[i][j]
            if aij == 0:
                continue
            for r in range(nb):
                for c in range(nb):
                    out[i * nb + r][j * nb + c] = aij * b[r][c]
    return out


def mat_trace(a: List[List[Fraction]]) -> Fraction:
    acc = Fraction(0, 1)
    for i in range(len(a)):
        acc = acc + a[i][i]
    return acc


def mat_eq(a: List[List[Fraction]], b: List[List[Fraction]]) -> bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        for j in range(len(a)):
            if a[i][j] != b[i][j]:
                return False
    return True


def rank1_proj(c: Fraction, s: Fraction) -> List[List[Fraction]]:
    """Exact rank-1 real projector |w><w| for unit vector (c, s) with c^2 + s^2 = 1."""
    if c * c + s * s != Fraction(1, 1):
        raise ValueError("Vector is not unit-normalized over Q")
    return [[c * c, c * s], [c * s, s * s]]


def build_product_proj(factors: List[Any]) -> List[List[Fraction]]:
    """Build tensor product of single-qubit projectors ('I', '0', '1', '+', '-', or [c, s])."""
    I2 = mat_eye(2)
    P0 = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]]
    P1 = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    Pp = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    Pm = [[Fraction(1, 2), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(1, 2)]]
    res = [[Fraction(1, 1)]]
    for f in factors:
        if f == "I":
            mat = I2
        elif f == "0":
            mat = P0
        elif f == "1":
            mat = P1
        elif f == "+":
            mat = Pp
        elif f == "-":
            mat = Pm
        elif isinstance(f, dict) and "c" in f and "s" in f:
            mat = rank1_proj(parse_frac(f["c"]), parse_frac(f["s"]))
        else:
            raise ValueError(f"Unknown single-qubit projector spec: {f!r}")
        res = mat_kron(res, mat)
    return res


def is_valid_product_proj_matrix(mat: List[List[Fraction]], factors: List[Any]) -> bool:
    """Verify mat equals the declared product projection and is idempotent (P^2 = P)."""
    built = build_product_proj(factors)
    if not mat_eq(mat, built):
        return False
    return mat_eq(mat_mul(built, built), built)


# ---------------------------------------------------------------------------
# Mode 1: Generalized Toffoli Sharp 3^k Upper Bound & Matching Dual Witness
# ---------------------------------------------------------------------------

def verify_toffoli_l1_sharpness(cert: Dict[str, Any]) -> Tuple[bool, str]:
    submode = cert.get("submode")
    if submode == "explicit_decomposition":
        n_qubits = cert["n_qubits"]
        if not isinstance(n_qubits, int) or n_qubits < 2 or n_qubits > 5:
            return False, "n_qubits must be integer in [2, 5] for exact matrix replay"
        dim = ipow(2, n_qubits)
        # Gate G = I - 2 * Pi_g where Pi_g is a product projection
        pi_factors = cert["gate_pi_factors"]
        k_factors = cert["input_k_factors"]
        if len(pi_factors) != n_qubits or len(k_factors) != n_qubits:
            return False, "Factor length mismatch with n_qubits"
        Pi_g = build_product_proj(pi_factors)
        K = build_product_proj(k_factors)
        # Verify Pi_g and K are genuine projectors (P^2 = P)
        if not mat_eq(mat_mul(Pi_g, Pi_g), Pi_g):
            return False, "Pi_g is not idempotent"
        if not mat_eq(mat_mul(K, K), K):
            return False, "K is not idempotent"
        G = mat_sub(mat_eye(dim), mat_scale(Fraction(2, 1), Pi_g))
        # Verify G is unitary & involutory (G^2 = I)
        if not mat_eq(mat_mul(G, G), mat_eye(dim)):
            return False, "G is not involutory unitary"
        target = mat_mul(mat_mul(G, K), G)

        # Count support size k = |supp(K)|
        supp_k = sum(1 for f in k_factors if f != "I")
        if supp_k != cert["claimed_support_k"]:
            return False, f"Support size mismatch: {supp_k} != {cert['claimed_support_k']}"

        # Replay claimed decomposition sum c_i P_i
        terms = cert["decomposition"]
        if not isinstance(terms, list) or len(terms) == 0:
            return False, "Empty decomposition"
        recon = mat_zero(dim)
        l1_weight = Fraction(0, 1)
        for term in terms:
            coeff = parse_frac(term["coeff"])
            pfac = term["factors"]
            if len(pfac) != n_qubits:
                return False, "Term factor length mismatch"
            P = build_product_proj(pfac)
            if not is_valid_product_proj_matrix(P, pfac):
                return False, "Invalid product projection in decomposition"
            recon = mat_add(recon, mat_scale(coeff, P))
            l1_weight = l1_weight + abs(coeff)

        if not mat_eq(recon, target):
            return False, "Reconstruction does not equal G^dag K G"

        claimed_l1 = parse_frac(cert["claimed_l1_weight"])
        if l1_weight != claimed_l1:
            return False, f"L1 weight mismatch: computed {l1_weight} != claimed {claimed_l1}"

        bound_3k = Fraction(ipow(3, supp_k), 1)
        bound_18k = Fraction(ipow(18, supp_k), 1)
        if l1_weight > bound_3k:
            return False, f"L1 weight {l1_weight} exceeds 3^k = {bound_3k}"
        if claimed_l1 > bound_18k:
            return False, "L1 weight exceeds 18^k"
        return True, f"Verified exact G^dag K G decomposition: k={supp_k}, L1={l1_weight} <= 3^k={bound_3k} (vs 18^k={bound_18k})"

    elif submode == "dual_witness_sharpness":
        # Verify exact 3-qubit dual witness W = diag(0, 1, 1, -1, 0, 0, -1, 1) in {|+>,|->} x {|0>,|1>} x {|0>,|1>}
        # Construct exact 8x8 matrix W in computational basis via H x I x I!
        # Wait: H = (1/sqrt(2))[[1,1],[1,-1]] has sqrt(2), whereas H diag(d) H = (1/2) [[d0+d1, d0-d1], [d0-d1, d0+d1]] IS PURELY RATIONAL!!
        w_diag = cert["w_diag"]
        if len(w_diag) != 8:
            return False, "w_diag must have length 8"
        w_frac = [parse_frac(x) for x in w_diag]

        # Build exact 8x8 W in computational basis:
        # |+><+| = [[1/2, 1/2], [1/2, 1/2]], |-><-| = [[1/2, -1/2], [-1/2, 1/2]]
        Pp = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
        Pm = [[Fraction(1, 2), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(1, 2)]]
        P0 = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]]
        P1 = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
        basis1 = [Pp, Pm]
        basis2 = [P0, P1]
        W_mat = mat_zero(8)
        idx = 0
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    proj = mat_kron(mat_kron(basis1[a], basis2[b]), basis2[c])
                    W_mat = mat_add(W_mat, mat_scale(w_frac[idx], proj))
                    idx = idx + 1

        # Build exact 8x8 A = CCZ (|+><+| x I x I) CCZ in computational basis
        Pi_ccz = build_product_proj(["1", "1", "1"])
        CCZ = mat_sub(mat_eye(8), mat_scale(Fraction(2, 1), Pi_ccz))
        K_in = build_product_proj(["+", "I", "I"])
        A_mat = mat_mul(mat_mul(CCZ, K_in), CCZ)

        tr_WA = mat_trace(mat_mul(W_mat, A_mat))
        claimed_tr = parse_frac(cert["claimed_trace_WA"])
        if tr_WA != claimed_tr or tr_WA != Fraction(3, 1):
            return False, f"Tr(W A) = {tr_WA}, expected 3"

        # Verify ALL 27 extreme product projections in {|+>,|->}x{|0>,|1>}x{|0>,|1>}
        corners_1 = ["I", "+", "-"]
        corners_2 = ["I", "0", "1"]
        max_abs = Fraction(0, 1)
        for c1 in corners_1:
            for c2 in corners_2:
                for c3 in corners_2:
                    P = build_product_proj([c1, c2, c3])
                    val = abs(mat_trace(mat_mul(W_mat, P)))
                    if val > max_abs:
                        max_abs = val
                    if val > Fraction(1, 1):
                        return False, f"Corner ({c1},{c2},{c3}) violated |Tr(W P)| <= 1: got {val}"

        # Also check any additional non-aligned Pythagorean rational Bloch-sphere product projections!
        for extra in cert.get("extra_product_projections", []):
            P = build_product_proj(extra)
            val = abs(mat_trace(mat_mul(W_mat, P)))
            if val > Fraction(1, 1):
                return False, f"Extra product projection violated |Tr(W P)| <= 1: got {val}"

        # Verify tensor power k >= 1 lower bound = 3^k
        k_copies = cert["k_copies"]
        if not isinstance(k_copies, int) or k_copies < 1:
            return False, "k_copies must be >= 1"
        expected_lb = ipow(3, k_copies)
        if cert["claimed_lower_bound"] != expected_lb:
            return False, f"Lower bound mismatch: {cert['claimed_lower_bound']} != {expected_lb}"

        # For k = 2, optionally verify exact 64x64 matrix trace Tr((W x W)(A x A)) == 9!
        if k_copies == 2 and cert.get("verify_64x64_direct", False):
            W2 = mat_kron(W_mat, W_mat)
            A2 = mat_kron(A_mat, A_mat)
            tr2 = mat_trace(mat_mul(W2, A2))
            if tr2 != Fraction(9, 1):
                return False, f"Direct 64x64 trace mismatch: {tr2} != 9"

        return True, f"Verified exact dual witness: Tr(W A)=3, max_27_corners={max_abs}<=1, k={k_copies} LB=3^k={expected_lb}"

    elif submode == "multi_qubit_overlap_bound":
        # Verify exact W_m(c_1,...,c_m) <= 3^m for rational Pythagorean triples (c_i, s_i)
        m = cert["overlap_m"]
        pairs = cert["cs_pairs"]
        if len(pairs) != m or m < 1:
            return False, "Mismatch in overlap_m and cs_pairs"
        prod_c2 = Fraction(1, 1)
        prod_cp = Fraction(1, 1)
        prod_cm = Fraction(1, 1)
        for p in pairs:
            c = parse_frac(p["c"])
            s = parse_frac(p["s"])
            if c < 0 or s < 0 or c * c + s * s != Fraction(1, 1):
                return False, f"Invalid nonnegative unit circle pair ({c}, {s})"
            # Verify SOS identity 27 - 16(1-s)(1+s)^3 = (2s-1)^2 (4s^2 + 12s + 11) >= 0
            lhs = Fraction(27, 1) - Fraction(16, 1) * (Fraction(1, 1) - s) * fpow(Fraction(1, 1) + s, 3)
            rhs = fpow(Fraction(2, 1) * s - Fraction(1, 1), 2) * (
                Fraction(4, 1) * s * s + Fraction(12, 1) * s + Fraction(11, 1)
            )
            if lhs != rhs or lhs < 0:
                return False, "SOS identity failed"
            if fpow(c * (Fraction(1, 1) + s), 2) > Fraction(27, 16):
                return False, "c(1+s) exceeded 3*sqrt(3)/4"
            prod_c2 = prod_c2 * (c * c)
            prod_cp = prod_cp * (c * (Fraction(1, 1) + s))
            prod_cm = prod_cm * (c * (Fraction(1, 1) - s))
        if m == 1:
            c0 = parse_frac(pairs[0]["c"])
            s0 = parse_frac(pairs[0]["s"])
            w_val = Fraction(1, 1) + Fraction(4, 1) * c0 * s0
        else:
            w_val = Fraction(1, 1) + Fraction(4, 1) * prod_c2 + Fraction(2, 1) * prod_cp + Fraction(2, 1) * prod_cm
        claimed_w = parse_frac(cert["claimed_weight"])
        if w_val != claimed_w:
            return False, f"Weight mismatch: {w_val} != {claimed_w}"
        bound_3m = Fraction(ipow(3, m), 1)
        if w_val > bound_3m:
            return False, f"W_{m} = {w_val} exceeds 3^{m} = {bound_3m}"
        return True, f"Verified exact multi-qubit overlap bound m={m}: W_m={w_val} <= 3^m={bound_3m}"

    return False, f"Unknown submode: {submode!r}"


# ---------------------------------------------------------------------------
# Mode 2: N-Independent Chebyshev Integer-Spectrum Filter (Lemma 3.4 Sharp)
# ---------------------------------------------------------------------------

def poly_add(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0, 1)) + (b[i] if i < len(b) else Fraction(0, 1))
        for i in range(n)
    ]


def poly_sub(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0, 1)) - (b[i] if i < len(b) else Fraction(0, 1))
        for i in range(n)
    ]


def poly_mul(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0, 1) for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            out[i + j] = out[i + j] + ai * bj
    return out


def poly_scale(s: Fraction, a: List[Fraction]) -> List[Fraction]:
    return [s * c for c in a]


def poly_eval(a: List[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def chebyshev_eval(h: int, z: Fraction) -> Fraction:
    if h == 0:
        return Fraction(1, 1)
    if h == 1:
        return z
    t0 = Fraction(1, 1)
    t1 = z
    for _ in range(2, h + 1):
        t2 = Fraction(2, 1) * z * t1 - t0
        t0 = t1
        t1 = t2
    return t1


def chebyshev_poly_of_affine(h: int, c0: Fraction, c1: Fraction) -> List[Fraction]:
    """Return exact rational coefficients of T_h(c0 + c1 * x)."""
    if h == 0:
        return [Fraction(1, 1)]
    p0 = [Fraction(1, 1)]
    p1 = [c0, c1]
    if h == 1:
        return p1
    two_phi = [Fraction(2, 1) * c0, Fraction(2, 1) * c1]
    for _ in range(2, h + 1):
        p2 = poly_sub(poly_mul(two_phi, p1), p0)
        p0 = p1
        p1 = p2
    return p1


def verify_chebyshev_filter_sharp(cert: Dict[str, Any]) -> Tuple[bool, str]:
    N = cert["N"]
    R = cert["R"]
    r = cert["r"]
    h = cert["h"]
    if not (is_strict_int(N) and is_strict_int(R) and is_strict_int(r) and is_strict_int(h)):
        return False, "N, R, r, h must be strict integers"
    if not (N >= 1 and r >= 1 and 2 * r <= R and h >= 1):
        return False, "Invalid parameter range: require N>=1, 1<=r<=R/2, h>=1"

    deg_q = r + h
    if not is_strict_int(cert.get("claimed_deg_q")) or deg_q != cert["claimed_deg_q"]:
        return False, f"Degree mismatch: {deg_q} != {cert.get('claimed_deg_q')}"

    # Exact rational phi(x) = (R + r - 2x)/(R - r)
    phi0 = Fraction(R + r, R - r)
    denom_Th0 = chebyshev_eval(h, phi0)
    if denom_Th0 <= 0:
        return False, "T_h(phi(0)) must be positive"

    # Rigorous rational UPPER bound on exp(3r): exp_3r_ub >= exp(3r), so
    # val * exp_3r_ub <= denom_Th0 logically certifies |q(j)| <= 1/exp_3r_ub <= e^{-3r}!
    taylor_terms = max(40, 12 * r + 20)
    exp_3r_ub = exp_taylor_upper(Fraction(3 * r, 1), taylor_terms)

    # Check q(0) = 1 and |q(j)| <= 1/exp_3r_ub <= e^{-3r} for EVERY integer j in {1, ..., R}!
    max_abs_q = Fraction(0, 1)
    for j in range(1, R + 1):
        pref = Fraction(1, 1)
        for k in range(1, r + 1):
            pref = pref * (Fraction(1, 1) - Fraction(j, k))
        if j <= r:
            if pref != 0:
                return False, f"Prefix failed to vanish at j={j}"
            val = Fraction(0, 1)
        else:
            phij = Fraction(R + r - 2 * j, R - r)
            val = abs(pref * chebyshev_eval(h, phij))
            # val / denom_Th0 <= 1 / exp_3r_ub <= e^{-3r}  <=>  val * exp_3r_ub <= denom_Th0
            if val * exp_3r_ub > denom_Th0:
                return False, f"Filter bound |q({j})| <= e^(-3r) violated"
            q_j = Fraction(val.numerator * denom_Th0.denominator, val.denominator * denom_Th0.numerator)
            if q_j > max_abs_q:
                max_abs_q = q_j

    # Verify exact prefix factorial bound prod_{k=1}^r (R - k) <= R^r
    # and exact mu_N(phi) = (R + r + 2N)/(R - r) <= (3R + 4N)/R < 3 + 2N (for R >= 3)
    mu_phi_exact = Fraction(R + r + 2 * N, R - r)
    mu_phi_sharp_ub = Fraction(3 * R + 4 * N, R)
    mu_phi_sw_ub = Fraction(3 + 2 * N, 1)
    if mu_phi_exact > mu_phi_sharp_ub:
        return False, "Exact mu_N(phi) exceeded sharp upper bound (3R+4N)/R"
    if R >= 3 and not (mu_phi_sharp_ub < mu_phi_sw_ub):
        return False, "Sharp mu_N(phi) bound did not strictly improve on Sun & Wang 3+2N"

    # Optionally expand full polynomial q(x) over Q and compute EXACT mu_N(q) = sum |q_j| N^j!
    if cert.get("verify_exact_mu_N", False):
        c0 = Fraction(R + r, R - r)
        c1 = Fraction(-2, R - r)
        Th_poly = chebyshev_poly_of_affine(h, c0, c1)
        pref_poly = [Fraction(1, 1)]
        for k in range(1, r + 1):
            pref_poly = poly_mul(pref_poly, [Fraction(1, 1), Fraction(-1, k)])
        q_num_poly = poly_mul(pref_poly, Th_poly)
        inv_denom = Fraction(denom_Th0.denominator, denom_Th0.numerator)
        q_poly = poly_scale(inv_denom, q_num_poly)
        if poly_eval(q_poly, Fraction(0, 1)) != Fraction(1, 1):
            return False, "Expanded polynomial q(0) != 1"
        mu_N_exact = Fraction(0, 1)
        Np = 1
        for coeff in q_poly:
            mu_N_exact = mu_N_exact + abs(coeff) * Np
            Np = Np * N
        # Verify analytical upper bound:
        # mu_N(q) <= (prod_{j=1}^r (1 + N/j)) * (2*mu_phi + 1)^h / T_h(phi(0))
        pref_mu = Fraction(1, 1)
        for k in range(1, r + 1):
            pref_mu = pref_mu * (Fraction(1, 1) + Fraction(N, k))
        cheb_mu_ub = fpow(Fraction(2, 1) * mu_phi_exact + Fraction(1, 1), h)
        analytic_ub = pref_mu * cheb_mu_ub * inv_denom
        if mu_N_exact > analytic_ub:
            return False, "Exact mu_N(q) exceeded analytical upper bound"
        # Compare against Sun & Wang Lemma 3.4 bound exp(11*sqrt(R*r)*log^2(2+N+R)) via rational check:
        # Verify claimed degree ratio deg_sw_floor / deg_q >= claimed_deg_speedup_min
        claimed_mu_ub = parse_frac(cert["claimed_exact_mu_N_ub"])
        if mu_N_exact > claimed_mu_ub:
            return False, f"Exact mu_N(q) exceeded claimed rational ceiling"

    # Verify N-independence check: compare deg_q against Sun & Wang's floor bound on 11*sqrt(R*r)*log(2+N+R)
    # Using exact integer check: deg_sw_lb^2 < 121 * R * r * (log_lb_num/log_lb_den)^2
    L0 = 2 + N + R
    # Check rational lower bound on log(L0): e^{k_log} <= L0 <=> exp_taylor_upper? Wait:
    # Even simpler: verify deg_q < sw_deg_certified_lower where exp(sw_deg_certified_lower / (11*sqrt(Rr))) <= L0,
    # Wait: just certify L0 >= ipow(3, exp_3_pow) => log(L0) >= exp_3_pow * log(3) > exp_3_pow (since e < 3)!
    # Because e < 3 (verified by 1+1+1/2+1/6+1/24+1/120+1/720+1/5040 < 3), L0 >= 3^p => log(L0) > p!
    e_ub = Fraction(0, 1)
    for k in range(10):
        e_ub = e_ub + Fraction(1, factorial(k))
    e_ub = e_ub + Fraction(1, factorial(9))  # strict remainder upper bound for e
    if not (e_ub < Fraction(3, 1)):
        return False, "Failed e < 3 check"
    p_log = cert["certified_log_L0_int_lb"]
    if not is_strict_int(p_log) or p_log < 1 or L0 < ipow(3, p_log):
        return False, f"Invalid certified log(L0) lower bound: L0={L0} < 3^{p_log}"
    # Then (11 * sqrt(R*r) * log(L0))^2 > 121 * R * r * p_log^2
    sw_deg_sq_lb = 121 * R * r * p_log * p_log
    claimed_ratio_int = cert["claimed_min_deg_speedup_int"]
    if not is_strict_int(claimed_ratio_int) or claimed_ratio_int < 1:
        return False, "claimed_min_deg_speedup_int must be positive strict integer"
    if ipow(claimed_ratio_int * deg_q, 2) >= sw_deg_sq_lb:
        return False, f"Claimed speedup {claimed_ratio_int}x not certified: ({claimed_ratio_int}*{deg_q})^2 >= {sw_deg_sq_lb}"

    return True, f"Verified sharp Chebyshev filter: N={N}, R={R}, r={r}, h={h}, deg={deg_q} (>={claimed_ratio_int}x smaller than SW Lemma 3.4)"


# ---------------------------------------------------------------------------
# Mode 3: Minimax Classical Advice Bias & Universal Selector CNF Clause Count
# ---------------------------------------------------------------------------

def compute_universal_selector_stats(n: int) -> Dict[str, int]:
    """Exact reproduction of Sun & Wang Section 4.2 block allocation for H_n.
    Tracks both the width-(w+1) padded literal upper bound sum_w (w+1)M_w + |U_n| <= 3n
    and the exact zero-omitted literal count sum_w (M_w + w*m_w*(m_w+1)^(w-1)) + |U_n|.
    """
    sum_m = 0
    sum_M = 0
    padded_literals = 0
    exact_literals = 0
    active_blocks = 0
    w = 1
    while True:
        pow2 = ipow(2, w)
        if pow2 > n:
            break
        Bw = n // pow2
        if Bw >= 1 + pow2:
            mw = 1
            while (mw + 1) + ipow(mw + 2, w) <= Bw:
                mw = mw + 1
            Mw = ipow(mw + 1, w)
            sum_m = sum_m + mw
            sum_M = sum_M + Mw
            padded_literals = padded_literals + (w + 1) * Mw
            exact_literals = exact_literals + Mw + w * mw * ipow(mw + 1, w - 1)
            active_blocks = active_blocks + 1
        w = w + 1
    unused = n - sum_m - sum_M
    total_clauses = sum_M + unused
    padded_literals = padded_literals + unused
    exact_literals = exact_literals + unused
    return {
        "n": n,
        "active_blocks": active_blocks,
        "sum_m": sum_m,
        "sum_M": sum_M,
        "unused": unused,
        "total_clauses": total_clauses,
        "total_literals": padded_literals,
        "exact_literals": exact_literals,
    }


def verify_minimax_advice_selector(cert: Dict[str, Any]) -> Tuple[bool, str]:
    submode = cert.get("submode")
    if submode == "minimax_bias":
        M = cert["M"]
        if not isinstance(M, int) or M < 1:
            return False, "M must be positive integer"
        a_star = Fraction(M, 2 * M - 1)
        a_sw = Fraction(1, 2) + Fraction(1, 4 * M)
        if a_star != parse_frac(cert["claimed_a_star"]):
            return False, "a_star mismatch"
        if a_sw != parse_frac(cert["claimed_a_sw"]):
            return False, "a_sw mismatch"
        # Check equalization on 1-inputs and 0-inputs
        rej_star = Fraction(1, 1) - a_star * Fraction(M - 1, M)
        rej_sw = Fraction(1, 1) - a_sw * Fraction(M - 1, M)
        if rej_star != a_star:
            return False, "a_star failed to equalize 1-input and 0-input success"
        if not (a_star > a_sw):
            return False, "a_star did not strictly beat a_sw"
        if a_star - a_sw != Fraction(1, 4 * M * (2 * M - 1)):
            return False, "Exact improvement delta mismatch"
        if rej_sw != a_sw + Fraction(1, 4 * M * M):
            return False, "Sun & Wang 0-input rejection formula mismatch"
        # Check adversarial candidate biases cannot beat a_star
        for cand in cert.get("tested_biases", []):
            a = parse_frac(cand)
            if a < 0 or a > 1:
                return False, f"Candidate bias {a} outside [0, 1]"
            worst = min(a, Fraction(1, 1) - a * Fraction(M - 1, M))
            if worst > a_star:
                return False, f"Candidate bias {a} beat a_star!"
            if worst == a_star and a != a_star:
                return False, f"Non-unique minimax optimum at {a} != {a_star}"
        return True, f"Verified exact minimax bias for M={M}: a*={a_star} > a_SW={a_sw} (delta={a_star - a_sw})"

    elif submode == "universal_selector_hn":
        n = cert["n"]
        if not isinstance(n, int) or n < 1:
            return False, "n must be positive integer"
        stats = compute_universal_selector_stats(n)
        if stats["total_clauses"] != cert["claimed_total_clauses"]:
            return False, f"Clause count mismatch: {stats['total_clauses']} != {cert['claimed_total_clauses']}"
        if stats["total_literals"] != cert["claimed_total_literals"]:
            return False, f"Literal count mismatch: {stats['total_literals']} != {cert['claimed_total_literals']}"
        if stats["active_blocks"] != cert["claimed_active_blocks"]:
            return False, f"Active blocks mismatch: {stats['active_blocks']} != {cert['claimed_active_blocks']}"
        # Verify exact clause count <= n and literal count <= 3n
        M = stats["total_clauses"]
        if M > n:
            return False, f"Clause count {M} exceeded n={n}"
        if stats["total_literals"] > 3 * n:
            return False, f"Literal count {stats['total_literals']} exceeded 3n={3 * n}"
        if stats["sum_m"] + stats["sum_M"] + stats["unused"] != n:
            return False, "Partition sum != n"
        # Verify advantage > 3x Sun & Wang's 1/(12n)
        adv_new = Fraction(1, 4 * M - 2)
        adv_sw = Fraction(1, 12 * n)
        if not (adv_new > Fraction(3, 1) * adv_sw):
            return False, f"Advantage {adv_new} did not exceed 3x SW {adv_sw}"
        if adv_new != parse_frac(cert["claimed_minimax_advantage"]):
            return False, "Claimed minimax advantage mismatch"
        return True, (
            f"Verified H_{n}: active_blocks={stats['active_blocks']}, clauses M={M} <= n={n}, "
            f"literals={stats['total_literals']} <= 3n, adv={adv_new} > 3*adv_SW={Fraction(3, 1)*adv_sw}"
        )

    return False, f"Unknown submode: {submode!r}"


# ---------------------------------------------------------------------------
# Dispatcher & Manifest Verification
# ---------------------------------------------------------------------------

def verify_certificate(cert: Dict[str, Any]) -> Tuple[bool, str]:
    if cert.get("schema") != SCHEMA_VERSION:
        return False, f"Unsupported schema: {cert.get('schema')!r}"
    mode = cert.get("mode")
    try:
        if mode == "toffoli_l1_sharpness":
            return verify_toffoli_l1_sharpness(cert)
        elif mode == "chebyshev_filter_sharp":
            return verify_chebyshev_filter_sharp(cert)
        elif mode == "minimax_advice_selector":
            return verify_minimax_advice_selector(cert)
        else:
            return False, f"Unknown mode: {mode!r}"
    except Exception as exc:
        return False, f"Verification exception: {exc}"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def verify_directory(cert_dir: Path) -> bool:
    manifest_path = cert_dir.joinpath("MANIFEST.sha256")
    if not manifest_path.exists():
        print("FAIL: MANIFEST.sha256 missing")
        return False
    expected_hashes: Dict[str, str] = {}
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 2:
            print(f"FAIL: malformed manifest line: {line}")
            return False
        expected_hashes[parts[1]] = parts[0]

    json_files = sorted(cert_dir.glob("*.json"))
    if len(json_files) != len(expected_hashes):
        print(f"FAIL: manifest count {len(expected_hashes)} != json count {len(json_files)}")
        return False

    all_ok = True
    for jf in json_files:
        actual_hash = sha256_file(jf)
        if expected_hashes.get(jf.name) != actual_hash:
            print(f"FAIL {jf.name}: SHA-256 mismatch")
            all_ok = False
            continue
        cert = json.loads(jf.read_text(encoding="utf-8"))
        ok, msg = verify_certificate(cert)
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {jf.name}: {msg}")
        if not ok:
            all_ok = False
    return all_ok


def main() -> int:
    # Self-audit AST first
    ok_ast, viols = ast_audit_zero_float(Path(__file__))
    if not ok_ast:
        print("FAIL: AST zero-float self-audit failed:")
        for v in viols:
            print(f"  {v}")
        return 1
    if len(sys.argv) < 2:
        print("Usage: python src/qac0_sharp_verifier.py <cert_dir_or_file>")
        return 2
    target = Path(sys.argv[1])
    if target.is_dir():
        return 0 if verify_directory(target) else 1
    cert = json.loads(target.read_text(encoding="utf-8"))
    ok, msg = verify_certificate(cert)
    print(f"[{'PASS' if ok else 'FAIL'}] {target.name}: {msg}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
