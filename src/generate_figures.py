"""
Generate 3 publication-grade 300-DPI figures for Paper 96:
  fig1_toffoli_l1_sharpness.png
  fig2_chebyshev_filter_sharpening.png
  fig3_minimax_advice_selector.png
Author: Lluis Eriksson (CC-BY-4.0)
"""

from __future__ import annotations

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
})


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.9), dpi=300)

    # Panel (a): L1 weight vs support size k (log10 scale): 18^k vs exact optimal 3^k vs m-overlap curve
    ks = np.arange(1, 11)
    y_sw = 18.0 ** ks
    y_opt = 3.0 ** ks
    # Single-gate overlapping all m=k qubits: 7 + 2*(3*sqrt(3)/4)^k (for k>=3), 3 at k=1, 9 at k=2
    y_single = np.array([3.0, 9.0] + [7.0 + 2.0 * (3 * math.sqrt(3) / 4.0) ** k for k in range(3, 11)])

    ax1.semilogy(ks, y_sw, "o-", color="#c0392b", lw=2.0, ms=5.5, label=r"Sun & Wang Lemma 3.3 ($18^k$)")
    ax1.semilogy(ks, y_opt, "s-", color="#1f618d", lw=2.2, ms=5.5, label=r"Theorem A exact optimum ($3^k$, tight)")
    ax1.semilogy(ks, y_single, "^--", color="#1e8449", lw=1.8, ms=5.0, label=r"Single-gate $m=k$ overlap ($\leq 7 + 2(3\sqrt{3}/4)^k$)")
    ax1.fill_between(ks, y_opt, y_sw, color="#e6b0aa", alpha=0.22)
    ax1.annotate(r"$6^{10} \approx 6.05 \times 10^7\times$ tighter",
                 xy=(10, 3.0**10), xytext=(5.6, 5.0e5),
                 arrowprops=dict(arrowstyle="->", color="#7b241c", lw=1.2),
                 fontsize=8.3, color="#7b241c", fontweight="bold")
    ax1.set_xlabel(r"Product-projection support size $k = |\mathrm{supp}\,K|$")
    ax1.set_ylabel(r"Total $\ell_1$ product-projection weight")
    ax1.set_title(r"(a) Exponential $6^k$ Sharpening of Lemma 3.3")
    ax1.set_xticks(ks)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): m=1 exact spectral weight 1 + 2 sin(2 theta) vs theta, plus Pythagorean certs & dual witness
    theta = np.linspace(0, np.pi / 2, 400)
    w_m1 = 1.0 + 2.0 * np.sin(2 * theta)
    ax2.plot(theta * 180 / np.pi, w_m1, color="#1f618d", lw=2.2, label=r"$m=1$ weight $1 + 2\sin(2\theta)$")
    ax2.axhline(3.0, color="#7b241c", ls="--", lw=1.4, label=r"Dual witness LB = UB $= 3$ ($\mathrm{CCZ}$)")
    ax2.axhline(2.0, color="#1e8449", ls=":", lw=1.4, label=r"2-qubit $\mathrm{CZ}$ optimum $= 2$ (C03)")
    # Mark C01 (45 deg, 3.0) and C02 (arccos(3/5) = arctan(4/3) = 53.13 deg, 73/25=2.92)
    ax2.scatter([45.0], [3.0], color="#c0392b", s=55, zorder=5, label=r"C01 ($\theta=45^\circ$, $\ell_1 = 3$)")
    ax2.scatter([math.degrees(math.atan2(4, 3))], [73 / 25], color="#d68910", s=55, marker="D", zorder=5,
                label=r"C02 ($3$-$4$-$5$ triple, $\ell_1 = 73/25$)")
    ax2.set_xlabel(r"Overlap angle $\theta = \arccos|\langle a|w\rangle|$ (degrees)")
    ax2.set_ylabel(r"Single-gate $\ell_1$ weight ($m=1$)")
    ax2.set_title(r"(b) Exact $m=1$ Cancellation & Tightness at $\theta=45^\circ$")
    ax2.set_xlim(0, 90)
    ax2.set_ylim(0.85, 3.35)
    ax2.legend(loc="lower center", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig1_toffoli_l1_sharpness.png", dpi=300)
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.9), dpi=300)

    # Panel (a): Degree vs circuit width N (log-scale N = 10^2 .. 10^9) at fixed (R=100, r=10)
    Ns = np.logspace(2, 9, 200)
    R, r = 100, 10
    L0 = 2.0 + Ns + R
    deg_sw = 11.0 * math.sqrt(R * r) * np.log(L0)
    h_new = math.ceil(0.5 * math.sqrt(R * r) * (4.0 + math.log(R / r)) + 0.5 * math.sqrt(R / r) * math.log(2.0))
    deg_new = np.full_like(Ns, r + h_new)

    ax1.semilogx(Ns, deg_sw, color="#c0392b", lw=2.2, label=r"Sun & Wang Lemma 3.4 ($11\sqrt{Rr}\ln\Lambda_0$)")
    ax1.semilogx(Ns, deg_new, color="#1f618d", lw=2.4, label=rf"Theorem B ($N$-independent $\deg q = {r + h_new}$)")
    ax1.fill_between(Ns, deg_new, deg_sw, color="#f5b7b1", alpha=0.25)
    deg_ratio = deg_sw[-1] / (r + h_new)
    ax1.annotate(rf"${deg_ratio:.1f}\times$ smaller at $N=10^9$",
                 xy=(1e9, r + h_new), xytext=(2e5, 3800),
                 arrowprops=dict(arrowstyle="->", color="#1f618d", lw=1.2),
                 fontsize=8.5, color="#1f618d", fontweight="bold")
    ax1.set_xlabel(r"Circuit width $N$ (with fixed $R=100, r=10$)")
    ax1.set_ylabel(r"Chebyshev filter degree $\deg q$")
    ax1.set_title(r"(a) Complete Removal of Spurious $\ln N$ from $\deg q$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): log mu_N(q) vs log10 N (linear in log N vs quadratic in log^2 Lambda_0)
    logmu_sw = 11.0 * math.sqrt(R * r) * (np.log(L0) ** 2)
    mu_phi = (R + r + 2.0 * Ns) / (R - r)
    lam_phi = mu_phi + np.sqrt(mu_phi ** 2 + 1.0)
    log_pref = np.sum([np.log(1.0 + Ns / j) for j in range(1, r + 1)], axis=0)
    log_Th0 = 2.0 * h_new * math.sqrt(r / R) - math.log(2.0)
    logmu_new = log_pref + h_new * np.log(lam_phi) - log_Th0

    ax2.loglog(Ns, logmu_sw, color="#c0392b", lw=2.2, label=r"Sun & Wang ($11\sqrt{Rr}\ln^2\Lambda_0$)")
    ax2.loglog(Ns, logmu_new, color="#1e8449", lw=2.4, label=r"Theorem B (linear in $\ln(N/R)$)")
    ax2.fill_between(Ns, logmu_new, logmu_sw, color="#a9dfbf", alpha=0.25)
    logmu_ratio = logmu_sw[-1] / logmu_new[-1]
    ax2.annotate(rf"${logmu_ratio:.1f}\times$ smaller $\ln\mu_N(q)$" + "\n" + r"at $N=10^9$",
                 xy=(1e9, logmu_new[-1]), xytext=(1.5e5, 1.5e4),
                 arrowprops=dict(arrowstyle="->", color="#145a32", lw=1.2),
                 fontsize=8.3, color="#145a32", fontweight="bold")
    ax2.set_xlabel(r"Circuit width $N$ (fixed $R=100, r=10$)")
    ax2.set_ylabel(r"Weighted coefficient log-norm $\ln \mu_N(q)$")
    ax2.set_title(r"(b) Collapse of $\ln\mu_N(q)$ from $\ln^2\Lambda_0$ to $\ln(N/R)$")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig2_chebyshev_filter_sharpening.png", dpi=300)
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.9), dpi=300)

    # Panel (a): Worst-case success probability vs bias a for M=2 and M=4
    a = np.linspace(0.45, 1.0, 400)
    for M, col, ls in [(2, "#1f618d", "-"), (4, "#1e8449", "--")]:
        rej = 1.0 - a * (M - 1) / M
        worst = np.minimum(a, rej)
        ax1.plot(a, worst, color=col, lw=2.1, ls=ls, label=rf"$M={M}$ worst-case $\min(a, 1-a(1-1/M))$")
        a_star = M / (2 * M - 1)
        a_sw = 0.5 + 1.0 / (4 * M)
        ax1.scatter([a_star], [a_star], color=col, s=55, zorder=5)
        ax1.scatter([a_sw], [a_sw], color="#c0392b", marker="x", s=55, zorder=6)
    ax1.scatter([], [], color="#1f618d", s=45, label=r"Theorem C unique minimax $a^* = M/(2M-1)$")
    ax1.scatter([], [], color="#c0392b", marker="x", s=45, label=r"Sun & Wang $a_{\mathrm{SW}} = 1/2 + 1/(4M)$")
    ax1.set_xlabel(r"Classical advice coin bias $a = \Pr[C=1]$")
    ax1.set_ylabel(r"Worst-case success probability")
    ax1.set_title(r"(a) Exact Minimax Equalization ($M=2, 4$)")
    ax1.set_xlim(0.48, 0.92)
    ax1.set_ylim(0.48, 0.72)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Clause count ratio M(H_n)/n and Advantage ratio adv_new / adv_SW across n = 6..10000
    ns = [6, 10, 20, 50, 100, 250, 500, 1000, 2500, 5000, 10000]
    ratios = []
    clause_fracs = []
    for n in ns:
        sum_m = 0
        sum_M = 0
        w = 1
        while (1 << w) <= n:
            Bw = n // (1 << w)
            if Bw >= 1 + (1 << w):
                mw = 1
                while (mw + 1) + (mw + 2) ** w <= Bw:
                    mw += 1
                sum_m += mw
                sum_M += (mw + 1) ** w
            w += 1
        unused = n - sum_m - sum_M
        M_clauses = sum_M + unused
        clause_fracs.append(M_clauses / n)
        adv_new = 1.0 / (4 * M_clauses - 2)
        adv_sw = 1.0 / (12 * n)
        ratios.append(adv_new / adv_sw)

    ax2.semilogx(ns, ratios, "o-", color="#1f618d", lw=2.2, ms=5.5,
                 label=r"Advantage ratio $\mathrm{adv}^*(H_n) / (1/12n)$")
    ax2.axhline(3.0, color="#c0392b", ls="--", lw=1.5, label=r"Universal $>3\times$ threshold ($M \leq n$)")
    ax2.set_xlabel(r"Input length $n$ of universal selector CNF $H_n$")
    ax2.set_ylabel(r"Worst-case advantage ratio over Sun & Wang")
    ax2.set_title(r"(b) Exact Clause Count $M(H_n) \leq n$ Gives $>3\times$ Gain")
    ax2.set_ylim(2.85, 4.6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_minimax_advice_selector.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 publication-grade figures in", OUT_DIR)
