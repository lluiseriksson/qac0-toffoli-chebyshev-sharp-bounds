"""
Comprehensive pytest suite for QAC0-SHARP-CERT-1.0 (Paper 96):
- AST zero-float self-audit
- All 16 certificates (C01-C16) + MANIFEST.sha256 verification
- Unit tests on exact matrix/polynomial/selector math
- 25+ adversarial forgery rejection tests across all 3 modes
Author: Lluis Eriksson (MIT License)
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from qac0_sharp_verifier import (  # noqa: E402
    SCHEMA_VERSION,
    ast_audit_zero_float,
    build_product_proj,
    chebyshev_eval,
    compute_universal_selector_stats,
    exp_taylor_upper,
    mat_eq,
    mat_eye,
    mat_mul,
    mat_scale,
    mat_sub,
    verify_certificate,
    verify_directory,
)

CERT_DIR = ROOT / "certificates"
ALL_CERTS = sorted(CERT_DIR.glob("*.json"))


def load_cert(prefix: str) -> dict:
    matches = [p for p in ALL_CERTS if p.name.startswith(prefix)]
    assert len(matches) == 1, f"Expected 1 cert with prefix {prefix}, found {matches}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


def test_ast_zero_float_audit():
    ok, viols = ast_audit_zero_float(ROOT / "src" / "qac0_sharp_verifier.py")
    assert ok, f"AST audit violations: {viols}"


def test_ast_audit_catches_float_and_eval(tmp_path: Path):
    bad1 = tmp_path / "bad1.py"
    bad1.write_text("x = 1.5\n", encoding="utf-8")
    ok, viols = ast_audit_zero_float(bad1)
    assert not ok and any("literal" in v for v in viols)

    bad2 = tmp_path / "bad2.py"
    bad2.write_text("x = eval('1+1')\n", encoding="utf-8")
    ok, viols = ast_audit_zero_float(bad2)
    assert not ok and any("eval" in v for v in viols)

    bad3 = tmp_path / "bad3.py"
    bad3.write_text("import math\nx = 1 / 2\ny = 2 ** 3\n", encoding="utf-8")
    ok, viols = ast_audit_zero_float(bad3)
    assert not ok and len(viols) >= 3

    bad4 = tmp_path / "bad4.py"
    bad4.write_text("from fractions import Fraction\nx = Fraction.from_float(0.5)\n", encoding="utf-8")
    ok, viols = ast_audit_zero_float(bad4)
    assert not ok and any("from_float" in v for v in viols)


def test_manifest_and_all_16_certs():
    assert len(ALL_CERTS) == 16
    assert verify_directory(CERT_DIR)


@pytest.mark.parametrize("cert_path", ALL_CERTS, ids=[p.name for p in ALL_CERTS])
def test_individual_certificate_passes(cert_path: Path):
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    ok, msg = verify_certificate(cert)
    assert ok, f"{cert_path.name} failed: {msg}"


def test_exact_ccz_involutory_and_diagonal_cancellation():
    Pi = build_product_proj(["1", "1", "1"])
    CCZ = mat_sub(mat_eye(8), mat_scale(Fraction(2, 1), Pi))
    assert mat_eq(mat_mul(CCZ, CCZ), mat_eye(8))
    K = build_product_proj(["+", "I", "I"])
    assert mat_eq(mat_mul(K, K), K)


def test_chebyshev_known_values():
    assert chebyshev_eval(0, Fraction(3, 2)) == Fraction(1, 1)
    assert chebyshev_eval(1, Fraction(3, 2)) == Fraction(3, 2)
    assert chebyshev_eval(2, Fraction(3, 2)) == Fraction(7, 2)
    assert chebyshev_eval(3, Fraction(3, 2)) == Fraction(9, 1)


def test_exp_taylor_upper_soundness():
    # Rigorous upper bound at x=1 must strictly exceed e (~2.7182818) and stay < 2.72
    ub1 = exp_taylor_upper(Fraction(1, 1), 10)
    assert ub1 > Fraction(27182818, 10000000)
    assert ub1 < Fraction(272, 100)
    # Rejects insufficient terms (terms + 1 < 2*x)
    with pytest.raises(ValueError):
        exp_taylor_upper(Fraction(10, 1), 5)


def test_universal_selector_small_n_threshold():
    # For n < 6, no block is active (B_1 = floor(n/2) < 3)
    for n in range(1, 6):
        st = compute_universal_selector_stats(n)
        assert st["active_blocks"] == 0
        assert st["total_clauses"] == n
        assert st["total_literals"] == n
        assert st["exact_literals"] == n
    st6 = compute_universal_selector_stats(6)
    assert st6["active_blocks"] == 1
    assert st6["total_clauses"] == 5 < 6
    assert st6["exact_literals"] <= st6["total_literals"] <= 18


# ---------------------------------------------------------------------------
# 28 Adversarial Forgery Rejection Tests
# ---------------------------------------------------------------------------

def test_forgery_01_wrong_schema():
    c = load_cert("C01")
    c["schema"] = "FAKE-1.0"
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_02_unknown_mode():
    c = load_cert("C01")
    c["mode"] = "bogus_mode"
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_03_c01_corrupted_coeff():
    c = load_cert("C01")
    c["decomposition"][1]["coeff"] = [-9, 10]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_04_c01_underreported_l1():
    c = load_cert("C01")
    c["claimed_l1_weight"] = [2, 1]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_05_c01_wrong_support_k():
    c = load_cert("C01")
    c["claimed_support_k"] = 2
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_06_c01_non_unit_pythagorean_vector():
    c = load_cert("C02")
    c["input_k_factors"][0] = {"c": [4, 5], "s": [4, 5]}
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_07_c01_empty_decomposition():
    c = load_cert("C01")
    c["decomposition"] = []
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_08_c05_dual_witness_violates_corner_bound():
    c = load_cert("C05")
    c["w_diag"][1] = [2, 1]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_09_c05_dual_witness_inflated_trace():
    c = load_cert("C05")
    c["claimed_trace_WA"] = [4, 1]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_10_c05_dual_witness_wrong_lower_bound():
    c = load_cert("C05")
    c["claimed_lower_bound"] = 4
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_11_c06_dual_witness_k2_wrong_lb():
    c = load_cert("C06")
    c["claimed_lower_bound"] = 10
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_12_c07_multi_overlap_wrong_weight():
    c = load_cert("C07")
    c["claimed_weight"] = [5, 1]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_13_c07_multi_overlap_non_unit_pair():
    c = load_cert("C07")
    c["cs_pairs"][0] = {"c": [1, 2], "s": [1, 2]}
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_14_c08_multi_overlap_negative_s():
    c = load_cert("C08")
    c["cs_pairs"][0] = {"c": [12, 13], "s": [-5, 13]}
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_15_c09_chebyshev_too_small_h():
    c = load_cert("C09")
    c["h"] = 3
    c["claimed_deg_q"] = 5
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_16_c09_chebyshev_wrong_deg():
    c = load_cert("C09")
    c["claimed_deg_q"] = 15
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_17_c09_chebyshev_overclaimed_mu_ub():
    c = load_cert("C09")
    c["claimed_exact_mu_N_ub"] = [10, 1]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_18_c09_chebyshev_overclaimed_speedup():
    c = load_cert("C09")
    c["claimed_min_deg_speedup_int"] = 500
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_19_c11_chebyshev_fake_log_lb():
    c = load_cert("C11")
    c["certified_log_L0_int_lb"] = 100
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_20_c12_chebyshev_r_gt_R_half():
    c = load_cert("C12")
    c["r"] = 60
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_21_c13_minimax_wrong_a_star():
    c = load_cert("C13")
    c["claimed_a_star"] = [3, 4]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_22_c14_minimax_wrong_a_sw():
    c = load_cert("C14")
    c["claimed_a_sw"] = [2, 3]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_23_c14_minimax_invalid_candidate_bias():
    c = load_cert("C14")
    c["tested_biases"].append([3, 2])
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_24_c15_selector_wrong_clause_count():
    c = load_cert("C15")
    c["claimed_total_clauses"] = 300
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_25_c16_selector_wrong_advantage():
    c = load_cert("C16")
    c["claimed_minimax_advantage"] = [1, 120000]
    ok, _ = verify_certificate(c)
    assert not ok


def test_forgery_26_tampered_manifest(tmp_path: Path):
    for p in CERT_DIR.iterdir():
        (tmp_path / p.name).write_bytes(p.read_bytes())
    c01 = tmp_path / "C01_ccz_m1_exact_l1_3.json"
    c01.write_text(c01.read_text(encoding="utf-8") + " ", encoding="utf-8")
    assert not verify_directory(tmp_path)


def test_forgery_27_chebyshev_zero_or_bool_speedup():
    c = load_cert("C09")
    c["claimed_min_deg_speedup_int"] = 0
    assert not verify_certificate(c)[0]
    c["claimed_min_deg_speedup_int"] = True
    assert not verify_certificate(c)[0]


def test_forgery_28_chebyshev_marginal_h_violates_exp_upper():
    # For R=10, r=2: h=11 gives max |q(j)| > e^{-6}, must be rejected by exp_taylor_upper!
    c = load_cert("C09")
    c["h"] = 10
    c["claimed_deg_q"] = 12
    c["verify_exact_mu_N"] = False
    assert not verify_certificate(c)[0]
