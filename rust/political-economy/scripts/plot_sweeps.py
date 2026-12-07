#!/usr/bin/env python3
"""Generate dependency-free SVG summary figures from `pe sweep all` CSV outputs."""

from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SWEEPS = ROOT / "sweeps"
FIGS = ROOT / "figures"
FIGS.mkdir(parents=True, exist_ok=True)


def load_csv(name: str) -> list[dict[str, str]]:
    with (SWEEPS / f"{name}.csv").open(newline="", encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


def svg_line_plot(
    filename: str,
    title: str,
    xlabel: str,
    ylabel: str,
    series: list[tuple[str, str, list[tuple[float, float]]]],
    hlines: list[tuple[float, str, str]] | None = None,
) -> None:
    w, h = 640, 360
    ml, mr, mt, mb = 68, 24, 42, 52
    pw, ph = w - ml - mr, h - mt - mb

    xs = [x for _, _, pts in series for x, _ in pts]
    ys = [y for _, _, pts in series for _, y in pts]
    if hlines:
        ys.extend(val for val, _, _ in hlines)
    xmin, xmax = min(xs), max(xs)
    ymin, ymax = min(ys), max(ys)
    if xmax == xmin:
        xmax += 1.0
    if ymax == ymin:
        ymax += 1.0
    ypad = 0.08 * (ymax - ymin)
    ymin -= ypad
    ymax += ypad

    def sx(x: float) -> float:
        return ml + (x - xmin) / (xmax - xmin) * pw

    def sy(y: float) -> float:
        return mt + (1.0 - (y - ymin) / (ymax - ymin)) * ph

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        '<rect width="100%" height="100%" fill="#faf9f6"/>',
        f'<text x="{ml}" y="25" font-family="ui-sans-serif,system-ui,sans-serif" font-size="14" font-weight="600" fill="#1c1917">{title}</text>',
        f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d6d3d1"/>',
    ]

    for i in range(5):
        frac = i / 4.0
        yv = ymin + frac * (ymax - ymin)
        yp = sy(yv)
        parts.append(f'<line x1="{ml}" y1="{yp:.1f}" x2="{ml + pw}" y2="{yp:.1f}" stroke="#e7e5e4" stroke-dasharray="2,3"/>')
        parts.append(f'<text x="{ml - 8}" y="{yp + 4:.1f}" text-anchor="end" font-family="ui-monospace,monospace" font-size="10" fill="#57534e">{yv:.2f}</text>')
        xv = xmin + frac * (xmax - xmin)
        xp = sx(xv)
        parts.append(f'<line x1="{xp:.1f}" y1="{mt}" x2="{xp:.1f}" y2="{mt + ph}" stroke="#e7e5e4" stroke-dasharray="2,3"/>')
        parts.append(f'<text x="{xp:.1f}" y="{mt + ph + 16}" text-anchor="middle" font-family="ui-monospace,monospace" font-size="10" fill="#57534e">{xv:.2f}</text>')

    if hlines:
        for val, color, label in hlines:
            yp = sy(val)
            parts.append(f'<line x1="{ml}" y1="{yp:.1f}" x2="{ml + pw}" y2="{yp:.1f}" stroke="{color}" stroke-width="1.2" stroke-dasharray="5,4"/>')
            parts.append(f'<text x="{ml + pw - 4}" y="{yp - 4:.1f}" text-anchor="end" font-family="ui-sans-serif,sans-serif" font-size="10" fill="{color}">{label}</text>')

    for idx, (label, color, pts) in enumerate(series):
        poly = " ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in pts)
        parts.append(f'<polyline fill="none" stroke="{color}" stroke-width="2" points="{poly}"/>')
        lx = ml + 12 + (idx % 3) * 185
        ly = mt + 16 + (idx // 3) * 16
        parts.append(f'<line x1="{lx}" y1="{ly - 3}" x2="{lx + 16}" y2="{ly - 3}" stroke="{color}" stroke-width="2.5"/>')
        parts.append(f'<text x="{lx + 22}" y="{ly}" font-family="ui-sans-serif,sans-serif" font-size="10" fill="#292524">{label}</text>')

    parts.append(f'<text x="{ml + pw / 2:.1f}" y="{h - 12}" text-anchor="middle" font-family="ui-sans-serif,sans-serif" font-size="11" fill="#44403c">{xlabel}</text>')
    parts.append(f'<text x="16" y="{mt + ph / 2:.1f}" text-anchor="middle" font-family="ui-sans-serif,sans-serif" font-size="11" fill="#44403c" transform="rotate(-90 16 {mt + ph / 2:.1f})">{ylabel}</text>')
    parts.append("</svg>")
    (FIGS / filename).write_text("\n".join(parts), encoding="utf-8")


def main() -> None:
    # 1. Monopoly: violence delta vs state_share for different v_state
    mon = load_csv("monopoly")
    colors = ["#1d4ed8", "#0f766e", "#65a30d", "#57534e", "#d97706", "#dc2626"]
    series = []
    for c, vs in zip(colors, ["0.2500", "0.7500", "1.2500", "1.7500", "2.2500", "2.7500"]):
        pts = [(float(r["state_share"]), float(r["violence_delta"])) for r in mon if r["v_state"] == vs]
        series.append((f"v_state={float(vs):.2f}", c, pts))
    svg_line_plot(
        "01_monopoly_violence_delta.svg",
        "Module 1: Realized Violence Change upon State Withdrawal",
        "Removed state enforcement share",
        "Violence delta (relocated - baseline)",
        series,
        hlines=[(0.0, "#44403c", "parity (v_state = 1.75)")],
    )

    # 2. Honour: reliability threshold vs legitimacy across weakness_cost
    hon = load_csv("honour")
    series = []
    for c, cw in zip(["#1d4ed8", "#d97706", "#dc2626"], ["2.0000", "6.0000", "12.0000"]):
        seen: dict[float, float] = {}
        for r in hon:
            if r["weakness_cost"] == cw:
                seen[float(r["legitimacy"])] = float(r["reliability_threshold"])
        pts = sorted(seen.items())
        series.append((f"cW={float(cw):.0f}", c, pts))
    svg_line_plot(
        "02_honour_threshold.svg",
        "Module 2: Reliability Threshold r* vs State Legitimacy L",
        "Perceived state legitimacy L",
        "Reliability threshold r* (honour below curve)",
        series,
        hlines=[(1.0, "#57534e", "r = 1.0 ceiling")],
    )

    # 3. Weapons: separating window width vs retractability
    weap = load_csv("weapons")
    pts_w = sorted({(float(r["retractability"]), float(r["window_width"])) for r in weap})
    svg_line_plot(
        "03_weapons_irreversibility.svg",
        "Module 3: Spence-Grafen Separating Window vs Retractability",
        "Retraction recovery fraction rho (0 = bone growth, 1 = cheap talk)",
        "Separating window width (1 - rho)(cL - cH)",
        [("window width", "#0f766e", pts_w)],
    )

    # 4. Scapegoat: visible target payoff vs debt stress across visibility
    scap = load_csv("scapegoat")
    series = []
    for c, vis in zip(["#57534e", "#1d4ed8", "#0f766e", "#d97706", "#dc2626"], ["0.2000", "0.4000", "0.6000", "0.8000", "1.0000"]):
        pts = [(float(r["debt_stress"]), float(r["visible_payoff"])) for r in scap if r["badge_visibility"] == vis]
        series.append((f"vis={float(vis):.1f}", c, pts))
    pts_led = sorted({(float(r["debt_stress"]), float(r["ledger_payoff"])) for r in scap})
    series.append(("actual ledger", "#1c1917", pts_led))
    svg_line_plot(
        "04_scapegoat_debt_stress.svg",
        "Module 4: Scapegoat Payoff vs Debt Stress (Embodiment vs Ledger)",
        "State debt stress sigma",
        "Attacker expected payoff",
        series,
        hlines=[(0.0, "#dc2626", "violence trigger (payoff > 0)")],
    )

    # 5. Religion: code welfare along escalating signalling race
    rel = load_csv("religion")
    pts_rel = [(float(r["code_strength"]), float(r["code_welfare"])) for r in rel]
    svg_line_plot(
        "05_religion_race_overshoot.svg",
        "Module 5: Code Welfare Along Escalating Signalling Race (M=9, c=1)",
        "Required code strength s_n",
        "Net code welfare W(s) = M*s/(1+s) - c*s",
        [("W(s_n), optimum at s*=2", "#b45309", pts_rel)],
        hlines=[(0.0, "#dc2626", "zero net welfare (s = 8)")],
    )

    # 6. Rules and the good: multilevel welfare across agency a and conditions theta
    rul = load_csv("rules")
    series = []
    for c, th in zip(["#1d4ed8", "#0f766e", "#57534e", "#d97706", "#dc2626"], ["0.2000", "0.3500", "0.5000", "0.6500", "0.8000"]):
        pts = [(float(r["agency"]), float(r["welfare"])) for r in rul if r["condition"] == th]
        series.append((f"theta={float(th):.2f}", c, pts))
    svg_line_plot(
        "06_rules_interior_good.svg",
        "Module 6: Multilevel Welfare vs Agency (Both Extremes Collapse)",
        "Individual agency allocation a on [0, 10]",
        "Multilevel welfare W(B, k, theta, a)",
        series,
        hlines=[(0.0, "#dc2626", "good-region boundary (W > 0)")],
    )

    # 7. Authority gradient: attractor bias vs gradient g
    auth = load_csv("authority")
    pts_att = sorted({(float(r["gradient"]), float(r["structural_bias"])) for r in auth})
    svg_line_plot(
        "07_authority_gradient_trap.svg",
        "Module 7: Learner Structural Bias vs Authority Gradient g (m=4)",
        "Authority gradient g",
        "|attractor - balanced mean| (max bias = 4.0)",
        [("attractor bias", "#7c2d12", pts_att)],
        hlines=[(4.0, "#dc2626", "full capture at authority cut y_0")],
    )

    # 8. Layered stack: combined loss vs applier error at between_var = 20 (eGFR case)
    stk = load_csv("stack")
    sub = [r for r in stk if r["between_var"] == "20.0000"]
    series = [
        ("censored truth + applier", "#d97706", [(float(r["applier_error"]), float(r["combined_censored"])) for r in sub]),
        ("unconnected low-D verdicts", "#dc2626", [(float(r["applier_error"]), float(r["combined_unconnected"])) for r in sub]),
        ("layered stack", "#0f766e", [(float(r["applier_error"]), float(r["combined_stacked"])) for r in sub]),
    ]
    svg_line_plot(
        "08_layered_stack_dominance.svg",
        "Module 8: Layered Stack Dominance (between_var=20, eGFR CONJECTURE)",
        "High-D applier verdict error e_app",
        "Combined loss (truth MSE + verdict cost)",
        series,
    )

    # 9. Debt as a code layer: jubilee average welfare vs cadence T
    dbt = load_csv("debt")
    pts_jub = [(float(r["cadence"]), float(r["jubilee_avg_welfare"])) for r in dbt]
    no_reset_val = float(dbt[0]["no_reset_avg_welfare"])
    svg_line_plot(
        "09_debt_jubilee_optimum.svg",
        "Module 9: Periodic Clean-Slate Jubilee Welfare vs Cadence T",
        "Jubilee reset cadence T (periods)",
        "Average per-period welfare",
        [("jubilee avg welfare (T* ≈ 8.49)", "#0f766e", pts_jub)],
        hlines=[
            (0.0, "#57534e", "zero net welfare"),
            (no_reset_val, "#dc2626", f"never reset (H=40: {no_reset_val:.2f})"),
        ],
    )

    # 10. History as a stack of code layers: credit advantage vs stranger share across mobile violence
    hist = load_csv("history")
    series = []
    for c, mv in zip(["#0f766e", "#d97706", "#dc2626"], ["0.1000", "0.4000", "0.7000"]):
        pts = [(float(r["stranger_share"]), float(r["credit_advantage"])) for r in hist if r["mobile_violence"] == mv]
        series.append((f"mobile_violence={float(mv):.1f}", c, pts))
    svg_line_plot(
        "10_history_regime_stack.svg",
        "Module 10: Virtual Credit Advantage vs Stranger Share & Violence",
        "Stranger encounter share q",
        "Credit advantage (loss_bullion - loss_credit)",
        series,
        hlines=[(0.0, "#1c1917", "regime boundary (credit > 0 > bullion)")],
    )

    # 11. Voluntary signal vs enforced rule: voluntary vs mandated welfare across exposure
    sig = load_csv("signal")
    sub_sig = [r for r in sig if r["info_value"] == "5.0000"]
    series = [
        ("voluntary (opt-out protected)", "#0f766e", [(float(r["exposure"]), float(r["voluntary_welfare"])) for r in sub_sig]),
        ("enforced mandate (pooling)", "#dc2626", [(float(r["exposure"]), float(r["mandate_welfare"])) for r in sub_sig]),
    ]
    svg_line_plot(
        "11_voluntary_vs_mandated_signal.svg",
        "Module 11: Voluntary Signal vs Enforced Mandate Across Exposure (ΔI=5, S=4)",
        "Individual risk exposure lambda",
        "Individual net welfare",
        series,
        hlines=[(0.0, "#57534e", "opt-out baseline (0)")],
    )

    # 12. Synchrony as the primitive: effective dimension & welfare across coupling/forcing
    syn = load_csv("synchrony")
    vol = [r for r in syn if r["regime"] == "voluntary_coupling"]
    frc = [r for r in syn if r["regime"] == "imposed_forcing"]
    svg_line_plot(
        "12_synchrony_dimension_vs_forcing.svg",
        "Module 12: Effective Dimension (PR) vs Voluntary Coupling & Imposed Forcing (N=24)",
        "Drive strength (K for voluntary, F for imposed forcing)",
        "Participation ratio (effective dimension)",
        [
            ("voluntary phase PR", "#0f766e", [(float(r["coupling"]), float(r["phase_pr"])) for r in vol]),
            ("imposed forcing phase PR", "#dc2626", [(float(r["forcing"]), float(r["phase_pr"])) for r in frc]),
            ("imposed forcing full-state PR", "#d97706", [(float(r["forcing"]), float(r["full_state_pr"])) for r in frc]),
        ],
        hlines=[(1.0, "#1c1917", "full phase-lock limit (PR = 1)")],
    )

    # 13. Channel saturation: faster-is-slower jam vs multi-channel throughput restoration
    chn = load_csv("channel")
    series = []
    for c, m in zip(["#dc2626", "#d97706", "#0f766e"], ["1", "2", "4"]):
        pts = [(float(r["drive"]), float(r["sim_throughput"])) for r in chn if r["num_channels"] == m]
        series.append((f"m={m} channel(s) (sim)", c, pts))
    svg_line_plot(
        "13_channel_saturation_jam_and_fix.svg",
        "Module 13: Faster-is-Slower Jam vs Multi-Channel Throughput (C=4, u_crit=4)",
        "Total upstream push drive U",
        "Realized effective throughput",
        series,
        hlines=[(4.0, "#57534e", "single-channel capacity C = 4")],
    )

    # 14. Rule lifecycle, corruption, politics, and post-reset drop
    lfc = load_csv("lifecycle")
    svg_line_plot(
        "14_rule_lifecycle_corruption_reset.svg",
        "Module 14: Rule Lifecycle Welfare & Post-Reset Recovery (reset at t=24)",
        "Time t (code reset at t = 24)",
        "Welfare (and corruption share × 10)",
        [
            ("strict enforcement", "#dc2626", [(float(r["time"]), float(r["strict_welfare"])) for r in lfc]),
            ("grease (informal override)", "#d97706", [(float(r["time"]), float(r["grease_welfare"])) for r in lfc]),
            ("politics (continuous override)", "#0f766e", [(float(r["time"]), float(r["politics_welfare"])) for r in lfc]),
            ("corruption share × 10", "#1d4ed8", [(float(r["time"]), 10.0 * float(r["corruption_share"])) for r in lfc]),
        ],
        hlines=[(4.0, "#57534e", "break / reset threshold (W0 - cBreak = 4)")],
    )
    print(f"Wrote 14 SVG figures to {FIGS}")


if __name__ == "__main__":
    main()
