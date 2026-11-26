# Exact Optimal $3^k$ Generalized-Toffoli Decomposition, $N$-Independent Chebyshev Filters, and Minimax Advice for $\mathsf{AC}^0 \not\subseteq \mathsf{BQAC}^0/\mathsf{qpoly}$

**Author:** Lluis Eriksson  
**Certificate Schema:** `QAC0-SHARP-CERT-1.0`  
**Target Reference:** Xiaoming Sun & Jingheng Wang, *$\mathsf{AC}^0 \not\subseteq \mathsf{BQAC}^0/\mathsf{qpoly}$ via Sublinear-Degree Pauli Approximation*, [arXiv:2611.34803v1](https://arxiv.org/abs/2611.34803) (25 Nov 2026).

## Main Results
1. **Theorem A (Exact Optimal $3^k$ Toffoli Expansion):** Sharpens Lemma 3.3 of Sun & Wang (and `[GJL26]`, `[Kin26]`) from $18^k$ to **$3^k$** (a $6^k$ exponential improvement) with a matching universal lower bound $\ge 3^k$ via the multiplicative dual witness $W^{\otimes k}$, $W = \mathrm{diag}(0,1,1,-1,0,0,-1,1)$, cutting the backward peeling exponent from $4 s_{j-1}$ to $2.1 s_{j-1}$.
2. **Theorem B ($N$-Independent Chebyshev Filter):** Sharpens Lemma 3.4 by removing the spurious $\ln N$ dependence from $\deg q$ ($64.9\times$ smaller at $N=10^9, R=100, r=10$) and collapsing $\ln \mu_N(q)$ from $\ln^2\Lambda_0$ to linear $\ln(R/r)\ln(N/R)$ ($78.2\times$ smaller analytically, $78.3\times$ with exact prefix sum at $N=10^9$).
3. **Theorem C (Minimax Classical Advice & Clause Count of $H_n$):** Establishes the unique minimax bias $a^* = M/(2M-1)$ and repairs the clause-versus-literal count on $H_n$ ($M(H_n) = n - \sum m_w \le n$, not $3n$), boosting the guaranteed classical-advice advantage from $1/(12n)$ to $\ge 1/(4n-2)$ ($>3\times$, $\approx 4\times$ asymptotically).

## Verification & Reproduction
```bash
# 1. Build Lean 4.35.0 kernel (20 theorems, 0 sorry, 0 warnings, 0 Classical.choice)
cd lean && lake build && cd ..

# 2. Verify all 16 SHA-256 certificates with AST-audited zero-float verifier
python src/qac0_sharp_verifier.py certificates

# 3. Run full test suite (51/51 tests including 28 adversarial forgery attacks)
pytest -q
```

## Licenses
- Code, Lean 4 formalization, and JSON certificates: **MIT License** (`LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`) and figures: **CC-BY-4.0**.
