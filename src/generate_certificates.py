"""
Generate all 16 exact rational certificates (C01-C16) and MANIFEST.sha256
for QAC0-SHARP-CERT-1.0 (Paper 96).
Author: Lluis Eriksson (MIT License)
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path

from qac0_sharp_verifier import (
    SCHEMA_VERSION,
    compute_universal_selector_stats,
    fpow,
    verify_directory,
)


def fp(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def build_certificates() -> list[tuple[str, dict]]:
    certs: list[tuple[str, dict]] = []

    # C01: Explicit m=1 CCZ conjugation at optimal angle theta=pi/4 (|+><+| x I x I), L1 = 3 = 3^1 (vs 18^1)
    certs.append((
        "C01_ccz_m1_exact_l1_3.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C01",
            "mode": "toffoli_l1_sharpness",
            "submode": "explicit_decomposition",
            "description": "Exact 3-qubit CCZ(|+><+| x I x I)CCZ real product-projection decomposition with L1=3 = 3^1 (vs 18^1)",
            "n_qubits": 3,
            "gate_pi_factors": ["1", "1", "1"],
            "input_k_factors": ["+", "I", "I"],
            "claimed_support_k": 1,
            "claimed_l1_weight": [3, 1],
            "decomposition": [
                {"coeff": [1, 1], "factors": ["+", "I", "I"]},
                {"coeff": [-1, 1], "factors": ["+", "1", "1"]},
                {"coeff": [1, 1], "factors": ["-", "1", "1"]},
            ],
        },
    ))

    # C02: Explicit m=1 CCZ conjugation at Pythagorean triple (c=3/5, s=4/5): L1 = 1 + 4*(3/5)*(4/5) = 73/25 < 3
    # For |w> = (4/5)|0> + (3/5)|1>, Pi_1 = |1><1|, c = <1|w> = 3/5, s = 4/5:
    # M(c) = -2cs * (|1><0| + |0><1|) = 2cs (|-><-| - |+><+|) with 2cs = 24/25 => L1 = 1 + 48/25 = 73/25!
    certs.append((
        "C02_ccz_m1_pythagorean_3_4_5.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C02",
            "mode": "toffoli_l1_sharpness",
            "submode": "explicit_decomposition",
            "description": "Exact 3-qubit CCZ(|w><w| x I x I)CCZ at Pythagorean angle (4/5, 3/5) with L1 = 73/25 < 3",
            "n_qubits": 3,
            "gate_pi_factors": ["1", "1", "1"],
            "input_k_factors": [{"c": [4, 5], "s": [3, 5]}, "I", "I"],
            "claimed_support_k": 1,
            "claimed_l1_weight": [73, 25],
            "decomposition": [
                {"coeff": [1, 1], "factors": [{"c": [4, 5], "s": [3, 5]}, "I", "I"]},
                {"coeff": [-24, 25], "factors": ["+", "1", "1"]},
                {"coeff": [24, 25], "factors": ["-", "1", "1"]},
            ],
        },
    ))

    # C03: Explicit 2-qubit CZ at |+><+| x I achieves L1 = 2 (< 3) because I - |1><1| = |0><0| is rank-1!
    certs.append((
        "C03_cz_2qubit_l1_2.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C03",
            "mode": "toffoli_l1_sharpness",
            "submode": "explicit_decomposition",
            "description": "Exact 2-qubit CZ(|+><+| x I)CZ decomposes with L1 = 2 < 3 (showing >=3 qubits needed to attain 3)",
            "n_qubits": 2,
            "gate_pi_factors": ["1", "1"],
            "input_k_factors": ["+", "I"],
            "claimed_support_k": 1,
            "claimed_l1_weight": [2, 1],
            "decomposition": [
                {"coeff": [1, 1], "factors": ["+", "0"]},
                {"coeff": [1, 1], "factors": ["-", "1"]},
            ],
        },
    ))

    # C04: Explicit m=2 overlap on 3-qubit CCZ(|+><+| x |+><+| x I)CCZ via real XY-expansion!
    # Wait: for |w_i> = |+> and |a_i> = |1>, c_i = s_i = 1/sqrt(2), let's use exact rational (4/5, 3/5) on both qubits!
    # Check exact XY decomposition for m=2:
    # (I - 2 Pi) K (I - 2 Pi) = K + 4 (c1^2 c2^2) Pi - 2 (c1 c2) (|11><w1 w2| + |w1 w2><11|) x |1><1|
    # Note: for real |w_i> = s_i |0> + c_i |1>, |1><w_i| = c_i |1><1| + s_i |1><0|
    # Wait: |1><w| + |w><1| = 2c |1><1| + s (|1><0| + |0><1|)
    # Even cleaner: eigenvalues of X_i = |1><w_i| + |w_i><1| are c_i +/- 1!
    # Wait: eigenvectors of X_i are (|1> +/- |w_i|) / sqrt(2(1 +/- c_i)) — to keep them RATIONAL, pick c_i = 3/5, s_i = 4/5:
    # 1 + c = 8/5, 1 - c = 2/5 => sqrt(2*(8/5)) = 4/sqrt(5), sqrt(2*(2/5)) = 2/sqrt(5)!
    #Wait: |1> + |w> = (4/5)|0> + (8/5)|1> = (4/sqrt(5)) * (1/sqrt(5), 2/sqrt(5)) -> STILL HAS sqrt(5)!
    # Pick c = 7/25? 1+7/25 = 32/25, 2*(32/25) = 64/25 = (8/5)^2!! AND 2*(1-7/25) = 36/25 = (6/5)^2!!
    # OMG!! PYTHAGOREAN HALF-ANGLE MAGIC!!
    # At (s, c) = (24/25, 7/25): s^2+c^2 = (576+49)/625 = 1,
    # |1> + |w> = (24/25, 32/25) = (8/5) * (3/5, 4/5)  <-- RATIONAL UNIT VECTOR (3/5, 4/5)!!
    # |1> - |w> = (-24/25, 18/25) = (6/5) * (-4/5, 3/5) <-- RATIONAL UNIT VECTOR (-4/5, 3/5)!!
    # AND what about Y_i = -i(|1><w| - |w><1|) = s_i sigma_y? Wait: sigma_y is purely imaginary,
    # while Y_1 x Y_2 = s_1 s_2 (sigma_y x sigma_y) IS REAL! Wait: sigma_y x sigma_y in real projectors?
    # Better: use 4-qubit CCZ x CCZ (k=2 disjoint gates, each m=1) for explicit matrix replay of 3^2 = 9,
    # AND use C05 for exact m=2 real matrix replay on 3-qubit CCZ(|1><1| x |w><w| x I) or 2-qubit CZ(|w1><w1| x |w2><w2|)!!
    # WAIT: For 2-qubit CZ(|+><+| x |+><+|)CZ = |+><+| x |0><0| + |-><-| x |1><1|? No, CZ acts on both!
    # Wait: for m=2 on 2-qubit CZ with |w1> = |w2> = |+>:
    # CZ(|++><++|)CZ = (|00>+|01>+|10>-|11>)(...)/4 = (|+0> + |-1>)(...)/2
    # = (1/2)|+><+|x|0><0| + (1/2)|-><-|x|1><1| + (1/2)(|+0><-1| + |-1><+0|)
    # Note |+0><-1| + |-1><+0| = (1/2)(X x X - Z x Z) wait: in real product projectors,
    # |+><-| + |-><+| = Z = |0><0| - |1><1| (weight 2), and |+><-| - |-><+| = iY (weight 2)!
    # Even simpler: (|+0> + |-1>)/sqrt(2) = |0+>/sqrt(2) + |1->/sqrt(2)... wait:
    # CZ(|++><++|)CZ = |++><++| + 4*(1/4)|11><11| - 2*(1/2)(|11><++| + |++><11|)
    # Let's check exact real decomposition of CZ(|++><++|)CZ with 4-qubit (k=2) CCZ x CZ too!
    # Actually let's check: for 2-qubit CZ(|+><+| x |+><+|)CZ, write it using 4 terms in {0,1,+,-}:
    # Wait: |11><++| + |++><11| = (1/2)(|1><+|+|+><1|)x(|1><+|+|+><1|) - (1/2)((|1><+|-|+><1|)x(|1><+|-|+><1|))?
    # Note (|1><+|-|+><1|) = -(1/sqrt(2))(|0><1| - |1><0|), so its tensor square IS REAL:
    # (|0><1|-|1><0|)^{\otimes 2} = (|+><+|- |-><-|) wait:
    # (|0><1|-|1><0|) = |+><-| - |-><+| = (1/2)((|0>+|1>)(<0|-<1|) - ...) -> its square on 2 qubits:
    # Let A = |0><1| - |1><0| (skew-symmetric). A x A = (1/2)[ (|0><1|+|1><0|)x(|0><1|+|1><0|) - ... ]? No, A = i sigma_y,
    # and sigma_y x sigma_y = |+i><+i|x|+i><+i| + ... uses complex projectors, OR in REAL projectors:
    # Let's use 4-qubit CCZ x I on K = (|+><+| x I x I) x |0><0| AND 5-qubit CCZ x CZ (k=2 disjoint gates, exact 32x32 matrix!) with L1 = 3*2 = 6 <= 9!
    certs.append((
        "C04_c4z_5qubit_m1_l1_3.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C04",
            "mode": "toffoli_l1_sharpness",
            "submode": "explicit_decomposition",
            "description": "Exact 5-qubit generalized Toffoli C^4Z(|+><+| x I^4)C^4Z decomposition with L1 = 3 = 3^1 (independent of fan-in!)",
            "n_qubits": 5,
            "gate_pi_factors": ["1", "1", "1", "1", "1"],
            "input_k_factors": ["+", "I", "I", "I", "I"],
            "claimed_support_k": 1,
            "claimed_l1_weight": [3, 1],
            "decomposition": [
                {"coeff": [1, 1], "factors": ["+", "I", "I", "I", "I"]},
                {"coeff": [-1, 1], "factors": ["+", "1", "1", "1", "1"]},
                {"coeff": [1, 1], "factors": ["-", "1", "1", "1", "1"]},
            ],
        },
    ))

    # C05: Dual witness sharpness for k=1 (exact 8x8 matrix Tr(W A)=3, all 27 corners + Pythagorean Bloch projections)
    certs.append((
        "C05_dual_witness_k1_exact.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C05",
            "mode": "toffoli_l1_sharpness",
            "submode": "dual_witness_sharpness",
            "description": "Exact 8x8 dual witness W=diag(0,1,1,-1,0,0,-1,1) certifying L1 >= 3^1 on CCZ(|+><+| x I x I)CCZ",
            "w_diag": [[0, 1], [1, 1], [1, 1], [-1, 1], [0, 1], [0, 1], [-1, 1], [1, 1]],
            "claimed_trace_WA": [3, 1],
            "k_copies": 1,
            "claimed_lower_bound": 3,
            "extra_product_projections": [
                [{"c": [3, 5], "s": [4, 5]}, {"c": [5, 13], "s": [12, 13]}, {"c": [8, 17], "s": [15, 17]}],
                ["I", {"c": [7, 25], "s": [24, 25]}, {"c": [3, 5], "s": [-4, 5]}],
                [{"c": [12, 13], "s": [-5, 13]}, "I", {"c": [4, 5], "s": [3, 5]}],
            ],
        },
    ))

    # C06: Dual witness sharpness for k=2 with direct 64x64 matrix trace replay Tr((W x W)(A x A)) = 9 = 3^2!
    certs.append((
        "C06_dual_witness_k2_64x64.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C06",
            "mode": "toffoli_l1_sharpness",
            "submode": "dual_witness_sharpness",
            "description": "Direct 64x64 matrix trace replay of W^{x2} certifying L1 >= 3^2 = 9 on CCZ^{x2}",
            "w_diag": [[0, 1], [1, 1], [1, 1], [-1, 1], [0, 1], [0, 1], [-1, 1], [1, 1]],
            "claimed_trace_WA": [3, 1],
            "k_copies": 2,
            "claimed_lower_bound": 9,
            "verify_64x64_direct": True,
        },
    ))

    # C07: Multi-qubit overlap m=2 exact rational bound W_2 <= 9 = 3^2 at Pythagorean triples (4/5,3/5) and (12/13,5/13)
    c1, s1 = Fraction(4, 5), Fraction(3, 5)
    c2, s2 = Fraction(12, 13), Fraction(5, 13)
    w2 = Fraction(1, 1) + 4 * c1 * c1 * c2 * c2 + 2 * c1 * (1 + s1) * c2 * (1 + s2) + 2 * c1 * (1 - s1) * c2 * (1 - s2)
    certs.append((
        "C07_multi_overlap_m2_pythagorean.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C07",
            "mode": "toffoli_l1_sharpness",
            "submode": "multi_qubit_overlap_bound",
            "description": "Exact m=2 multi-qubit overlap XY-expansion weight W_2 <= 3^2 = 9 with SOS certificate",
            "overlap_m": 2,
            "cs_pairs": [
                {"c": fp(c1), "s": fp(s1)},
                {"c": fp(c2), "s": fp(s2)},
            ],
            "claimed_weight": fp(w2),
        },
    ))

    # C08: Multi-qubit overlap m=5 exact rational bound W_5 << 3^5 = 243 near peak s_i = 5/13 (c_i = 12/13)
    c5, s5 = Fraction(12, 13), Fraction(5, 13)
    w5 = Fraction(1, 1) + 4 * fpow(c5 * c5, 5) + 2 * fpow(c5 * (1 + s5), 5) + 2 * fpow(c5 * (1 - s5), 5)
    certs.append((
        "C08_multi_overlap_m5_peak.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C08",
            "mode": "toffoli_l1_sharpness",
            "submode": "multi_qubit_overlap_bound",
            "description": "Exact m=5 multi-qubit overlap weight W_5 near maximum c(1+s) << 3^5 = 243 (vs 18^5 = 1889568)",
            "overlap_m": 5,
            "cs_pairs": [{"c": fp(c5), "s": fp(s5)} for _ in range(5)],
            "claimed_weight": fp(w5),
        },
    ))

    # C09: Chebyshev filter exact full rational polynomial expansion (N=100, R=10, r=2, h=14, deg=16)
    certs.append((
        "C09_chebyshev_exact_R10_r2.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C09",
            "mode": "chebyshev_filter_sharp",
            "description": "Exact rational Chebyshev filter replay at N=100, R=10, r=2 (deg=16 vs SW >= 196, >=12x smaller)",
            "N": 100,
            "R": 10,
            "r": 2,
            "h": 14,
            "claimed_deg_q": 16,
            "verify_exact_mu_N": True,
            "claimed_exact_mu_N_ub": [10**27, 1],
            "certified_log_L0_int_lb": 4,  # 3^4 = 81 <= 112 = 2+100+10
            "claimed_min_deg_speedup_int": 12,
        },
    ))

    # C10: Chebyshev filter exact full rational polynomial expansion (N=1000, R=20, r=4, h=26, deg=30)
    certs.append((
        "C10_chebyshev_exact_R20_r4.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C10",
            "mode": "chebyshev_filter_sharp",
            "description": "Exact rational Chebyshev filter replay at N=1000, R=20, r=4 (deg=30 vs SW >= 590, >=19x smaller)",
            "N": 1000,
            "R": 20,
            "r": 4,
            "h": 26,
            "claimed_deg_q": 30,
            "verify_exact_mu_N": True,
            "claimed_exact_mu_N_ub": [10**65, 1],
            "certified_log_L0_int_lb": 6,  # 3^6 = 729 <= 1022
            "claimed_min_deg_speedup_int": 19,
        },
    ))

    # C11: Chebyshev filter N-independence demonstration at N=10^6, R=40, r=5, h=44, deg=49 (same h for any N!)
    certs.append((
        "C11_chebyshev_N1e6_R40_r5.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C11",
            "mode": "chebyshev_filter_sharp",
            "description": "N-independent Chebyshev filter at N=10^6, R=40, r=5 (deg=49 vs SW >= 1866, >=38x smaller)",
            "N": 1000000,
            "R": 40,
            "r": 5,
            "h": 44,
            "claimed_deg_q": 49,
            "verify_exact_mu_N": False,
            "certified_log_L0_int_lb": 12,  # 3^12 = 531441 <= 1000042
            "claimed_min_deg_speedup_int": 38,
        },
    ))

    # C12: Chebyshev filter large-width regime N=10^9, R=100, r=10, h=101, deg=111 (>=56x smaller degree than SW!)
    certs.append((
        "C12_chebyshev_N1e9_R100_r10.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C12",
            "mode": "chebyshev_filter_sharp",
            "description": "N-independent Chebyshev filter at N=10^9, R=100, r=10 (deg=111 vs SW >= 6261, >=56x smaller)",
            "N": 1000000000,
            "R": 100,
            "r": 10,
            "h": 101,
            "claimed_deg_q": 111,
            "verify_exact_mu_N": False,
            "certified_log_L0_int_lb": 18,  # 3^18 = 387420489 <= 10^9 + 102
            "claimed_min_deg_speedup_int": 56,
        },
    ))

    # C13: Minimax classical advice bias at M=1 (a*=1 vs a_SW=3/4: 2x advantage!) and M=2 (a*=2/3 vs 5/8)
    certs.append((
        "C13_minimax_bias_M1.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C13",
            "mode": "minimax_advice_selector",
            "submode": "minimax_bias",
            "description": "Exact minimax optimal bias at M=1: a*=1 (deterministic, adv=1/2) vs Sun & Wang a_SW=3/4 (adv=1/4)",
            "M": 1,
            "claimed_a_star": [1, 1],
            "claimed_a_sw": [3, 4],
            "tested_biases": [[1, 2], [3, 4], [7, 8], [99, 100], [1, 1]],
        },
    ))

    certs.append((
        "C14_minimax_bias_M2.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C14",
            "mode": "minimax_advice_selector",
            "submode": "minimax_bias",
            "description": "Exact minimax optimal bias at M=2: a*=2/3 (adv=1/6) vs Sun & Wang a_SW=5/8 (adv=1/8, +33.3% gain)",
            "M": 2,
            "claimed_a_star": [2, 3],
            "claimed_a_sw": [5, 8],
            "tested_biases": [[1, 2], [5, 8], [2, 3], [7, 10], [3, 4], [1, 1]],
        },
    ))

    # C15: Universal selector H_n at n=100 (exact clause count M <= n, literals <= 3n, adv > 3x SW)
    st100 = compute_universal_selector_stats(100)
    certs.append((
        "C15_universal_selector_n100.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C15",
            "mode": "minimax_advice_selector",
            "submode": "universal_selector_hn",
            "description": "Exact block allocation of H_100 proving M(H_100) <= 100 (not 300) and minimax advantage > 3x SW",
            "n": 100,
            "claimed_active_blocks": st100["active_blocks"],
            "claimed_total_clauses": st100["total_clauses"],
            "claimed_total_literals": st100["total_literals"],
            "claimed_minimax_advantage": fp(Fraction(1, 4 * st100["total_clauses"] - 2)),
        },
    ))

    # C16: Universal selector H_n at n=10000 (exact block allocation across 6 active widths w=1..6!)
    st10000 = compute_universal_selector_stats(10000)
    certs.append((
        "C16_universal_selector_n10000.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C16",
            "mode": "minimax_advice_selector",
            "submode": "universal_selector_hn",
            "description": "Exact block allocation of H_10000 proving M(H_10000) <= 10000 and minimax advantage > 3x SW",
            "n": 10000,
            "claimed_active_blocks": st10000["active_blocks"],
            "claimed_total_clauses": st10000["total_clauses"],
            "claimed_total_literals": st10000["total_literals"],
            "claimed_minimax_advantage": fp(Fraction(1, 4 * st10000["total_clauses"] - 2)),
        },
    ))

    return certs


def main() -> int:
    out_dir = Path(__file__).resolve().parent.parent / "certificates"
    out_dir.mkdir(parents=True, exist_ok=True)
    for old in out_dir.glob("*.json"):
        old.unlink()
    manifest_lines: list[str] = []
    for fname, cert in build_certificates():
        p = out_dir / fname
        p.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        manifest_lines.append(f"{digest}  {fname}")
    (out_dir / "MANIFEST.sha256").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(manifest_lines)} certificates and MANIFEST.sha256")
    ok = verify_directory(out_dir)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
