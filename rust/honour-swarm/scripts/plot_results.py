#!/usr/bin/env python3
"""Generate publication-quality figures for the honour-swarm results note."""

from __future__ import annotations

import csv
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Editorial archival palette (warm parchment background, muted ink, terracotta, slate, sage)
PALETTE = {
    "bg": "#FAF8F4",
    "panel": "#FFFFFF",
    "ink": "#1F242B",
    "muted": "#5C6470",
    "grid": "#E5E0D8",
    "stacked": "#1F6F5B",      # deep pine / sage
    "unsupervised": "#C44D34", # muted terracotta
    "censored": "#3E5C8A",     # archival slate blue
    "forged": "#B87A14",       # ochre
    "accent": "#6E3B6E",       # plum
}


def setup_style() -> None:
    plt.rcParams.update(
        {
            "figure.facecolor": PALETTE["bg"],
            "axes.facecolor": PALETTE["panel"],
            "axes.edgecolor": "#C8C2B8",
            "axes.linewidth": 0.9,
            "axes.labelcolor": PALETTE["ink"],
            "axes.titlecolor": PALETTE["ink"],
            "xtick.color": PALETTE["ink"],
            "ytick.color": PALETTE["ink"],
            "text.color": PALETTE["ink"],
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "legend.frameon": True,
            "legend.facecolor": PALETTE["panel"],
            "legend.edgecolor": "#D6D0C4",
            "legend.fontsize": 9,
            "grid.color": PALETTE["grid"],
            "grid.linewidth": 0.7,
        }
    )


def load_rows(csv_path: Path) -> list[dict[str, str]]:
    with csv_path.open("r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def plot_fig1_dimension_readout(rows: list[dict[str, str]], out_path: Path) -> None:
    unsup = sorted(
        [r for r in rows if r["regime"] == "unsupervised"], key=lambda r: int(r["d"])
    )
    cens = sorted(
        [r for r in rows if r["regime"] == "censored"], key=lambda r: int(r["d"])
    )
    stack = sorted(
        [r for r in rows if r["regime"] == "stacked_veto"], key=lambda r: int(r["d"])
    )

    d = np.array([int(r["d"]) for r in stack])
    mse_stack = np.array([float(r["mean_task_mse"]) for r in stack])
    mse_cens = np.array([float(r["mean_task_mse"]) for r in cens])
    th_stack = np.array([float(r["theory_mse_floor"]) for r in stack])
    th_cens = np.array([float(r["theory_mse_floor"]) for r in cens])

    harm_unsup = np.array([float(r["individual_harm"]) for r in unsup])
    harm_stack = np.array([float(r["individual_harm"]) for r in stack])
    th_harm_unsup = np.array([float(r["theory_badge_harm"]) for r in unsup])
    th_harm_stack = np.array([float(r["theory_badge_harm"]) for r in stack])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=200)

    # Panel A: Dimension-limited readout MSE & cost of banning noticing
    ax1.plot(
        d, th_cens, "--", color=PALETTE["censored"], lw=1.6, alpha=0.85, label="Lean bound (censored)"
    )
    ax1.plot(
        d, mse_cens, "o", color=PALETTE["censored"], ms=5.5, label="Simulated MSE (censored)"
    )
    ax1.plot(
        d, th_stack, "-", color=PALETTE["stacked"], lw=1.8, label="Lean floor (uncensored)"
    )
    ax1.plot(
        d, mse_stack, "s", color=PALETTE["stacked"], ms=5.5, label="Simulated MSE (uncensored)"
    )
    ax1.fill_between(
        d,
        th_stack,
        th_cens,
        color=PALETTE["censored"],
        alpha=0.10,
        label="Cost of banning noticing",
    )
    ax1.set_title("A. Dimension-Limited Readout & Censorship Cost")
    ax1.set_xlabel("Agent readout dimension d  (world individual D = 8)")
    ax1.set_ylabel("General-task MSE")
    ax1.set_xticks(d)
    ax1.set_ylim(-0.04, 1.05)
    ax1.grid(True, linestyle=":")
    ax1.legend(loc="upper right")

    # Panel B: Individual-level Badge harm vs dimension d
    ax2.plot(
        d, th_harm_unsup, "--", color=PALETTE["unsupervised"], lw=1.6, label="Lean Badge harm (unsupervised)"
    )
    ax2.plot(
        d, harm_unsup, "o", color=PALETTE["unsupervised"], ms=5.5, label="Simulated harm (unsupervised)"
    )
    ax2.plot(
        d, th_harm_stack, "-", color=PALETTE["stacked"], lw=1.8, label="Lean Badge harm (stacked veto)"
    )
    ax2.plot(
        d, harm_stack, "s", color=PALETTE["stacked"], ms=5.5, label="Simulated harm (stacked veto)"
    )
    ax2.set_title("B. Individual-Level Misclassification Harm vs. d")
    ax2.set_xlabel("Agent readout dimension d  (q = 0.25, cFP = 2.0)")
    ax2.set_ylabel("Mean individual harm per encounter")
    ax2.set_xticks(d)
    ax2.set_ylim(-0.03, 0.56)
    ax2.grid(True, linestyle=":")
    ax2.legend(loc="upper right")

    fig.suptitle(
        "Dimension-Limited Readout: Higher d Escapes Error; Veto Eliminates Low-d Individual Harm",
        fontsize=12,
        fontweight="bold",
        y=0.99,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.94])
    fig.savefig(out_path, dpi=200)
    plt.close(fig)


def plot_fig2_ablation(rows: list[dict[str, str]], out_path: Path) -> None:
    order = [
        ("ablation_no_honour_no_veto", "No honour\nno veto"),
        ("ablation_honour_forged", "Honour\nno audit"),
        ("ablation_honour_audited_no_veto", "Audited\nno veto"),
        ("ablation_honour_audited_no_cmd", "Audited\nno cmd"),
        ("ablation_censored_veto", "Censored\n+ veto"),
        ("ablation_full_stacked", "Stacked\n(all on)"),
    ]
    by_name = {r["regime"]: r for r in rows}
    labels = [lbl for _, lbl in order]
    x = np.arange(len(order))

    task_succ = np.array([float(by_name[k]["task_success"]) for k, _ in order])
    ind_harm = np.array([float(by_name[k]["individual_harm"]) for k, _ in order])
    viol_rate = np.array([float(by_name[k]["honour_violation_rate"]) for k, _ in order])
    soc_loss = np.array([float(by_name[k]["total_social_loss"]) for k, _ in order])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.7), dpi=200)

    w = 0.26
    ax1.bar(x - w, task_succ, width=w, color=PALETTE["stacked"], label="Task success")
    ax1.bar(x, ind_harm, width=w, color=PALETTE["unsupervised"], label="Individual harm")
    ax1.bar(x + w, viol_rate, width=w, color=PALETTE["forged"], label="Honour violation rate")
    ax1.set_title("A. Mechanism Ablation at d = 2 (N = 24 agents)")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.3)
    ax1.set_ylabel("Rate / mean harm per step")
    ax1.set_ylim(0, 1.15)
    ax1.grid(True, axis="y", linestyle=":")
    ax1.legend(loc="upper right")

    bar_colors = [
        PALETTE["muted"],
        PALETTE["forged"],
        PALETTE["unsupervised"],
        PALETTE["accent"],
        PALETTE["censored"],
        PALETTE["stacked"],
    ]
    bars = ax2.bar(x, soc_loss, width=0.58, color=bar_colors)
    for rect, val in zip(bars, soc_loss):
        ax2.text(
            rect.get_x() + rect.get_width() / 2,
            val + 0.04,
            f"{val:.2f}",
            ha="center",
            va="bottom",
            fontsize=8.5,
            fontweight="bold",
        )
    ax2.set_title("B. Total Social Loss (MSE + Individual + Dishonour + Review)")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.3)
    ax2.set_ylabel("Total social loss per step")
    ax2.set_ylim(0, max(soc_loss) * 1.16)
    ax2.grid(True, axis="y", linestyle=":")

    fig.suptitle(
        "Mission Command Ablation: Forgery Breaks Honour; Append-Only Audit + Veto Minimizes Loss",
        fontsize=12,
        fontweight="bold",
        y=0.99,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.94])
    fig.savefig(out_path, dpi=200)
    plt.close(fig)


def plot_fig3_accountability_dominance(rows: list[dict[str, str]], out_path: Path) -> None:
    unsup = sorted(
        [r for r in rows if r["regime"] == "unsupervised"], key=lambda r: int(r["d"])
    )
    cens = sorted(
        [r for r in rows if r["regime"] == "censored"], key=lambda r: int(r["d"])
    )
    stack = sorted(
        [r for r in rows if r["regime"] == "stacked_veto"], key=lambda r: int(r["d"])
    )
    acc = sorted(
        [r for r in rows if r["regime"] == "accountability_sweep"],
        key=lambda r: float(r["accountability"]),
    )

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=200)

    # Panel A: Pareto frontier (Task success vs individual harm across d = 1..9)
    for series, color, marker, label in [
        (unsup, PALETTE["unsupervised"], "o", "Unsupervised swarm (d = 1..9)"),
        (cens, PALETTE["censored"], "^", "Censored swarm (d = 1..9)"),
        (stack, PALETTE["stacked"], "s", "Stacked veto swarm (d = 1..9)"),
    ]:
        xs = np.array([float(r["individual_harm"]) for r in series])
        ys = np.array([float(r["task_success"]) for r in series])
        ax1.plot(xs, ys, "-", color=color, lw=1.4, alpha=0.8)
        ax1.scatter(xs, ys, color=color, marker=marker, s=42, label=label, zorder=3)
        # Annotate d=1 and d=9 endpoints cleanly
        ax1.annotate(
            "d=1",
            (xs[0], ys[0]),
            textcoords="offset points",
            xytext=(6, -10 if label.startswith("Censored") else 4),
            fontsize=8,
            color=color,
        )
    ax1.annotate(
        "d=9",
        (float(stack[-1]["individual_harm"]), float(stack[-1]["task_success"])),
        textcoords="offset points",
        xytext=(7, -4),
        fontsize=8,
        color=PALETTE["stacked"],
        fontweight="bold",
    )
    ax1.set_title("A. Dominance Frontier (Top-Left Is Better)")
    ax1.set_xlabel("Mean individual misclassification harm")
    ax1.set_ylabel("General-task success rate")
    ax1.set_xlim(-0.03, 0.55)
    ax1.set_ylim(0.40, 1.05)
    ax1.grid(True, linestyle=":")
    ax1.legend(loc="lower right")

    # Panel B: Commander accountability phase transition α*
    alphas = np.array([float(r["accountability"]) for r in acc])
    harms = np.array([float(r["individual_harm"]) for r in acc])
    losses = np.array([float(r["total_social_loss"]) for r in acc])
    # Theoretical α* = c_review / ((1 - q) * (e_agent(d=2) - e_cmd) * c_fp)
    alpha_star = 0.15 / (0.450913 - 0.030000)

    ax2.plot(alphas, harms, "o-", color=PALETTE["unsupervised"], lw=1.8, ms=5.5, label="Individual harm")
    ax2.plot(alphas, losses, "s-", color=PALETTE["stacked"], lw=1.8, ms=5.5, label="Total social loss")
    ax2.axvline(
        alpha_star,
        color=PALETTE["ink"],
        linestyle="--",
        lw=1.3,
        label=f"Lean threshold α* = {alpha_star:.2f}",
    )
    ax2.axvspan(0.0, alpha_star, color=PALETTE["unsupervised"], alpha=0.08)
    ax2.text(
        alpha_star * 0.5,
        0.13,
        "Deniability\n(skips veto)",
        ha="center",
        va="center",
        fontsize=8.5,
        color=PALETTE["unsupervised"],
        fontweight="bold",
    )
    ax2.text(
        (alpha_star + 1.0) * 0.5,
        0.22,
        "Accountable\n(enforces veto)",
        ha="center",
        va="center",
        fontsize=8.5,
        color=PALETTE["stacked"],
        fontweight="bold",
    )
    ax2.set_title("B. Commander Accountability Removes Deniability (d = 2)")
    ax2.set_xlabel("Commander liability share α  (0 = deniable, 1 = full)")
    ax2.set_ylabel("Mean harm / social loss per step")
    ax2.set_xlim(-0.03, 1.03)
    ax2.set_ylim(0.0, 1.02)
    ax2.grid(True, linestyle=":")
    ax2.legend(loc="upper right")

    fig.suptitle(
        "Veto Dominance and Commander Accountability Alignment",
        fontsize=12,
        fontweight="bold",
        y=0.99,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.94])
    fig.savefig(out_path, dpi=200)
    plt.close(fig)


def main() -> None:
    setup_style()
    crate_dir = Path(__file__).resolve().parent.parent
    results_dir = crate_dir / "results"
    rows = load_rows(results_dir / "sweep.csv")
    plot_fig1_dimension_readout(rows, results_dir / "fig1_dimension_readout.png")
    plot_fig2_ablation(rows, results_dir / "fig2_ablation_mission_veto.png")
    plot_fig3_accountability_dominance(rows, results_dir / "fig3_accountability_dominance.png")
    print("Generated 3 figures in", results_dir)


if __name__ == "__main__":
    main()
