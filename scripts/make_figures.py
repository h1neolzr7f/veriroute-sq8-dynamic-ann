#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for VeriRoute-SQ8 directly from `data/*.json`."""
from __future__ import annotations

import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(REPO_ROOT, "data")
FIG_DIR = os.path.join(REPO_ROOT, "paper", "figures")


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.0,
        "axes.titlesize": 9.6,
        "axes.titleweight": "bold",
        "axes.labelsize": 8.9,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "legend.fontsize": 7.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def make_fig1(bm: dict, b1: dict) -> str:
    efs = ["ef48", "ef64", "ef96", "ef128", "ef192"]
    r_fp32 = [bm["pareto"][e]["fp32_1t"]["r10"] * 100.0 for e in efs]
    q_fp32 = [bm["pareto"][e]["fp32_1t"]["qps"] / 1000.0 for e in efs]
    r_fwht = [bm["pareto"][e]["sq8_fwht_1t"]["r10"] * 100.0 for e in efs]
    q_fwht1 = [bm["pareto"][e]["sq8_fwht_1t"]["qps"] / 1000.0 for e in efs]
    q_fwht8 = [bm["pareto"][e]["sq8_fwht_8t"]["qps"] / 1000.0 for e in efs]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.75), dpi=300)

    # Panel A: SIFT-1M M=32 Pareto Curve
    ax1.plot(r_fp32, q_fp32, marker="^", linewidth=2.0, markersize=5.5, color="#7F8C8D", label="MERIT FP32 (1T, 512 MB vecs)")
    ax1.plot(r_fwht, q_fwht1, marker="o", linewidth=2.2, markersize=5.8, color="#1F77B4", label="VeriRoute-SQ8 (1T, 128 MB codes)")
    ax1.plot(r_fwht, q_fwht8, marker="s", linewidth=2.2, markersize=5.5, color="#1B8A5A", label="VeriRoute-SQ8 (8T Quiescent Read)")
    ax1.annotate("1.93× (ef=48)", (r_fwht[0], q_fwht1[0]), textcoords="offset points", xytext=(8, 7),
                 fontsize=7.4, fontweight="bold", color="#154360")
    ax1.annotate("1.85× (ef=192)\nR@10=86.3%", (r_fwht[-1], q_fwht1[-1]), textcoords="offset points", xytext=(-56, 15),
                 fontsize=7.2, fontweight="bold", color="#154360",
                 arrowprops=dict(arrowstyle="->", color="#154360", lw=0.8))
    ax1.set_xlabel("Recall@10 (%)")
    ax1.set_ylabel("Throughput (kQPS)")
    ax1.set_xlim(72.5, 87.8)
    ax1.set_ylim(0, 34.5)
    ax1.set_title("(a) SIFT-1M Pareto (M=32)", pad=8)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # Panel B: 500,000-Vector (50%) In-Place Deletion Churn
    cats = ["M=16\nPre", "M=16\nPost-500k", "M=32\nPre", "M=32\nPost-500k"]
    qps_1t = [
        b1["bench_a"]["ef64"]["veric_sq8_fwht_1t"]["qps"] / 1000.0,
        b1["bench_b"]["post_del_fwht_1t_qps"] / 1000.0,
        bm["pareto"]["ef96"]["sq8_fwht_1t"]["qps"] / 1000.0,
        bm["churn_500k"]["fwht_1t_qps"] / 1000.0,
    ]
    qps_8t = [
        b1["bench_a"]["ef64"]["veric_sq8_fwht_8t"]["qps"] / 1000.0,
        b1["bench_b"]["post_del_fwht_8t_qps"] / 1000.0,
        bm["pareto"]["ef96"]["sq8_fwht_8t"]["qps"] / 1000.0,
        bm["churn_500k"]["fwht_8t_qps"] / 1000.0,
    ]
    r_labels = [
        f"R={b1['bench_a']['ef64']['veric_sq8_fwht_1t']['r10']*100:.1f}%",
        f"R={b1['bench_b']['post_del_fwht_r10']*100:.1f}%",
        f"R={bm['pareto']['ef96']['sq8_fwht_1t']['r10']*100:.1f}%",
        f"R={bm['churn_500k']['fwht_r10']*100:.1f}%",
    ]
    x = np.arange(len(cats))
    w = 0.36
    ax2.bar(x - w / 2, qps_1t, w, color="#1F77B4", alpha=0.92, label="1T FWHT-SQ8")
    b_8t = ax2.bar(x + w / 2, qps_8t, w, color="#1B8A5A", alpha=0.92, label="8T Quiescent Read")
    for bar, rlab in zip(b_8t, r_labels):
        h = bar.get_height()
        ax2.text(bar.get_x() + bar.get_width() / 2, h + 1.0, f"{h:.1f}k\n({rlab})",
                 ha="center", va="bottom", fontsize=7.0, fontweight="bold", color="#145A32")
    ax2.set_xticks(x, cats, fontsize=7.8)
    ax2.set_ylabel("Throughput (kQPS)")
    ax2.set_ylim(0, 46.5)
    ax2.set_title("(b) 500k Deletion (0 Stale, 0 Rebuild)", pad=8)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    fig.subplots_adjust(wspace=0.28)
    out = os.path.join(FIG_DIR, "fig1_sift1m_pareto_churn.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    return out


def make_fig2(b_real: dict, b_syn: dict) -> str:
    """Equal-Recall Pareto Curves (1T QPS vs Recall@10, M=32, equal 1-query API loops)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.85), dpi=300)

    def _plot_panel(ax, data, efs, title, xlim, ylim):
        specs = [
            ("veric_sq8_fwht_2stage_1t", "VeriRoute FWHT-SQ8 (2-stage)", "#1B8A5A", "o", 2.2),
            ("veric_sq8_fwht_pure_sq8_1t", "VeriRoute FWHT (Pure SQ8)", "#117A65", "D", 1.7),
            ("veric_fp32_merit_paired_1t", "MERIT FP32 (Paired)", "#7F8C8D", "^", 1.7),
            ("faiss_hnsw_flat_1t", "FAISS HNSWFlat (Static)", "#2E86C1", "s", 1.9),
            ("faiss_hnsw_sq8_1t", "FAISS HNSWSQ (Static)", "#8E44AD", "v", 1.7),
            ("usearch_i8_1t", "USearch I8", "#C0392B", "x", 1.6),
        ]
        for key, lab, col, mk, lw in specs:
            par = data["methods"][key]["pareto"]
            rs = [par[f"ef{e}"]["r10"] * 100.0 for e in efs]
            qs = [par[f"ef{e}"]["qps"] / 1000.0 for e in efs]
            ax.plot(rs, qs, marker=mk, linewidth=lw, markersize=4.6, color=col, label=lab)
        ax.set_xlabel("Recall@10 (%)")
        ax.set_ylabel("1-Thread Throughput (kQPS)")
        ax.set_xlim(*xlim)
        ax.set_ylim(*ylim)
        ax.set_title(title, pad=8)

    _plot_panel(
        ax1, b_real, [16, 32, 64, 96, 128, 192, 256, 384],
        "(a) Real BGE-base 768D (1.23×)", (88.0, 100.5), (0, 19.5)
    )
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=6.4)

    _plot_panel(
        ax2, b_syn, [32, 64, 128, 192, 256, 384],
        "(b) Synthetic 12× Outliers (M=32)", (88.0, 100.5), (0, 11.8)
    )
    # Highlight genuine equal-recall R@10=99.25% dominance over FAISS HNSWFlat (99.12%)
    fw128 = b_syn["methods"]["veric_sq8_fwht_2stage_1t"]["pareto"]["ef128"]
    ax2.annotate(
        "R=99.3%: 1.78× QPS\n& 3.64× P99 vs FAISS",
        xy=(fw128["r10"] * 100.0, fw128["qps"] / 1000.0),
        xytext=(94.0, 9.2),
        fontsize=6.7, fontweight="bold", color="#145A32",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#1B8A5A", alpha=0.92),
        arrowprops=dict(arrowstyle="->", color="#145A32", lw=0.9),
    )
    ax2.text(88.8, 0.55, "Raw SQ8 ≤ 49.3%, USearch I8 ≤ 7.1% (off-scale)",
             fontsize=6.5, color="#922B21", style="italic")

    fig.subplots_adjust(wspace=0.28)
    out = os.path.join(FIG_DIR, "fig2_768d_p99_showdown.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    return out


def make_fig3(b1: dict, b7: dict) -> str:
    bc = b1["bench_c"]
    m7 = b7["methods"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.60), dpi=300)

    labels = ["VeriRoute\nFP32", "Raw SQ8\n(No FWHT)", "USearch\nI8", "VeriRoute\nFWHT-SQ8"]
    rec1 = [bc["veric_fp32_1t"]["r10"] * 100, bc["veric_sq8_raw_1t"]["r10"] * 100,
            bc["usearch_i8_1t"]["r10"] * 100, bc["veric_sq8_fwht_1t"]["r10"] * 100]
    qps1 = [bc["veric_fp32_1t"]["qps"] / 1000, bc["veric_sq8_raw_1t"]["qps"] / 1000,
            bc["usearch_i8_1t"]["qps"] / 1000, bc["veric_sq8_fwht_1t"]["qps"] / 1000]
    cols = ["#7F8C8D", "#E67E22", "#C0392B", "#1B8A5A"]
    x = np.arange(len(labels))

    bars1 = ax1.bar(x, rec1, width=0.52, color=cols, alpha=0.92)
    for bar, r, q in zip(bars1, rec1, qps1):
        ax1.text(bar.get_x() + bar.get_width() / 2, r + 1.4, f"{r:.1f}%\n({q:.1f}k 1T)",
                 ha="center", va="bottom", fontsize=7.4, fontweight="bold" if r > 63.0 else "normal")
    ax1.set_xticks(x, labels, fontsize=7.8)
    ax1.set_ylabel("Recall@10 (%)")
    ax1.set_ylim(0, 81)
    ax1.set_title("(a) 1M × 128D (15× Outliers)", pad=8)

    rec2 = [m7["veric_fp32_1t"]["r10"] * 100, m7["veric_sq8_raw_1t"]["r10"] * 100,
            m7["usearch_i8_1t"]["r10"] * 100, m7["veric_sq8_fwht_1t"]["r10"] * 100]
    qps2 = [m7["veric_fp32_1t"]["qps"] / 1000, m7["veric_sq8_raw_1t"]["qps"] / 1000,
            m7["usearch_i8_1t"]["qps"] / 1000, m7["veric_sq8_fwht_1t"]["qps"] / 1000]
    bars2 = ax2.bar(x, rec2, width=0.52, color=cols, alpha=0.92)
    for bar, r, q in zip(bars2, rec2, qps2):
        ax2.text(bar.get_x() + bar.get_width() / 2, r + 1.5, f"{r:.1f}%\n({q:.1f}k 1T)",
                 ha="center", va="bottom", fontsize=7.4, fontweight="bold" if r > 67.0 else "normal")
    ax2.set_xticks(x, labels, fontsize=7.8)
    ax2.set_ylabel("Recall@10 (%)")
    ax2.set_ylim(0, 86)
    ax2.set_title("(b) 100k × 768D (12× Outliers, dim_rot=768)", pad=8)

    fig.subplots_adjust(wspace=0.28)
    out = os.path.join(FIG_DIR, "fig3_1m_outlier_rescue.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    return out


def main() -> None:
    os.makedirs(FIG_DIR, exist_ok=True)
    setup_style()
    b1 = json.load(open(os.path.join(DATA_DIR, "bench_1m_results.json"), encoding="utf-8"))
    bm = json.load(open(os.path.join(DATA_DIR, "bench_1m_m32_results.json"), encoding="utf-8"))
    b7 = json.load(open(os.path.join(DATA_DIR, "bench_768d_p99_results.json"), encoding="utf-8"))
    b_real = json.load(open(os.path.join(DATA_DIR, "bench_real_bge768d_pareto_v2.json"), encoding="utf-8"))
    b_syn = json.load(open(os.path.join(DATA_DIR, "bench_synth768d_pareto_v2.json"), encoding="utf-8"))
    print("Generated:", make_fig1(bm, b1))
    print("Generated:", make_fig2(b_real, b_syn))
    print("Generated:", make_fig3(b1, b7))


if __name__ == "__main__":
    main()
