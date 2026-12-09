# Law: crime, enforcement and informal order

Lean modules: `lean/FortyTwo/Law/Enforcement/` (aggregated by `lean/FortyTwo/Law.lean`). Namespace
`FortyTwo.Law.Enforcement.*`. All results are kernel-checked with the standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, `native_decide` or custom axioms.

**The question.** Even when everybody follows the law, enforcement is expensive: someone has to be
paid to watch. So informal arrangements (reputation, gossip, shunning, shared records) often do
the work. Throughout, *individuals act*: an offender, a monitor or police officer, a judge, a
contractor, a principal who commissions work, the members of a group. Firms, courts and states
are never treated as single agents.

**Labels.** PROVED (the Lean statement is the claim) · PROVED-WEAKER (says what is missing) ·
CONDITIONAL (premises listed) · DEFINITION · ILLUSTRATION (a witness or algebraic unpacking) ·
NAMED PREMISE · THESIS · BRIDGE (a classical published result, stated faithfully; `[verify]` marks
citation details not yet checked against the source).

**Sibling material, not repeated here.**
- Monitored sanctions with error in a commons, and the window of workable sanctions:
  `Anthro.Commons.Ostrom` (`workable_iff`), on the `wave2` branch.
- Reverse dominance (egalitarian sanctioning of would-be dominants): `Anthro.Power.ReverseDominance`,
  `wave2` branch.
- Norm internalisation (the private cost of breaking a norm): `Anthro.Culture.Internalisation`,
  `culture` branch. The shame parameter `h` in `Holdup` is the same idea, restated.
- Coase: the `economics3` branch (`FortyTwo.Economics.Coase`).
- Repeated games with grim trigger as a subgame-perfect equilibrium over full histories:
  `Signalling.Games.GrimTrigger` on `origin/main`. The engine below is different: a single
  person's keep-or-break decision problem with a *reach* or *rehiring* continuation weight.

---

## 0. The shared engine: keeping faith against a reputation (`Reputation`)

One person chooses, at each decision epoch, to keep faith or break it. Keeping pays `u_keep ≥ 0`
and continues with weight `β_keep ∈ [0,1)`; breaking pays `u_break` (any sign) and continues in
good standing with weight `β_break ∈ [0,1)`; a person no longer trusted earns `0`. A plan is any
sequence `ℕ → Bool`; its value is `∑ₖ (∏_{j<k} β(plan j))·u(plan k)`.

| Declaration | Statement in words | Label |
|---|---|---|
| `Problem`, `Problem.Valid`, `weight`, `term`, `value` | The decision problem and the value of a plan | DEFINITION |
| `summable_term` | Every plan's value converges absolutely | PROVED |
| `partial_succ` | Bellman decomposition of finite-horizon values | PROVED |
| `value_keepAlways` | Keeping forever is worth `u_keep/(1-β_keep)` | PROVED |
| `value_breakOnce` | Breaking once, then keeping, is worth `u_break + β_break·u_keep/(1-β_keep)` | PROVED |
| `keep_optimal_iff` | Keeping forever is optimal among **all** plans iff `u_break ≤ (1-β_break)·u_keep/(1-β_keep)` | PROVED |

Plans are indexed by decision epochs. Where epochs are separated by random waiting times (the
rehiring model), plans that depend on the waiting time are not covered; that they cannot do better
is a THESIS here (the one-shot deviation principle is not formalised).

## 1. Becker and the classical counterpoints (`Becker`)

G. S. Becker (1968), "Crime and Punishment: An Economic Approach", *Journal of Political Economy*
76(2), 169–217. A risk-neutral person commits iff the gain exceeds the expected sanction `p·f`;
detection costs `c(p)` (paid to people who watch), the fine is costless up to the wealth cap `W`.

| Declaration | Statement in words | Label |
|---|---|---|
| `Commits`, `Feasible`, `Deters` | Offence rule; `0≤p≤1`, `0≤f≤W`; nobody with gain ≤ `D` offends | DEFINITION |
| `deters_iff` | A policy deters `D` iff `D ≤ p·f` | PROVED |
| `becker_maximal_fine` | For strictly increasing `c` and `0<D≤W`: `(D/W, W)` deters; every feasible deterring policy costs at least `c(D/W)`; equal cost forces `p = D/W`, `f = W` (unique optimum, maximal fine). Proved in Lean for this model | BRIDGE |
| `max_minimises_iff` | Along a fixed expected sanction, a cost `A/f + B·f` (`B>0`) is minimised at the maximal fine over `[s,W]` iff `B·W² ≤ A` | PROVED |
| `iso_sanction_reduce` | Comparing feasible policies with `p·f = s` is comparing fines in `[s,W]` | PROVED |
| `riskCost` | Policing `k·p` plus a mean–variance risk premium `(ρ/2)p(1-p)f²` borne by each of `m` people who offend anyway | DEFINITION |
| `maximal_fine_optimal_iff_riskAverse` | With `m, ρ > 0`, `0<s<W`: the maximal fine minimises `riskCost` among policies with `p·f = s` iff `(mρ/2)·W² ≤ k` (a model in the line of Polinsky & Shavell 1979 [verify]) | PROVED |
| `wrongfulCost` | Policing `k·p` plus a loss `κ` per unit of sanction on each of `n` innocent people wrongly sanctioned with probability `ε` (independent of `p`) | DEFINITION |
| `maximal_fine_optimal_iff_wrongful` | The maximal fine is optimal iff `n·ε·κ·W² ≤ k·s`: for small deterrence targets the maximal fine is not optimal (a model in the line of Polinsky & Shavell [verify]) | PROVED |
| `wrongful_proportional_neutral` | If wrongful sanctions scale with policing (rate `ε·p`), the maximal fine is optimal again | PROVED |
| `PrefersGreater` | A person prefers the greater offence to the lesser | DEFINITION |
| `uniform_sanction_no_marginal_deterrence` | With a common `p` and the maximal fine on both offences, every person ranks the two offences exactly as with no sanctions at all | ILLUSTRATION (algebra) |
| `marginal_deterrence_forces` | For `p > 0`, a marginal deterrent `Δ` under common `p` forces the lesser fine to `≤ W - Δ/p` | PROVED |
| `marginal_deterrence_cost` | For `0 < D`, `0 ≤ Δ`, `D+Δ ≤ W`: deterring the lesser offence to `D` and keeping a marginal deterrent `Δ` needs `p ≥ (D+Δ)/W` (in place of the `D/W` of deterrence alone), and this bound is attained | PROVED |

NAMED PREMISES: in the risk-aversion counterpoint, the deterrence target is held at the expected
sanction `s` and the risk premium enters only the social cost; the premium is mean–variance. In
the wrongful-conviction counterpoint, harm to the wrongly sanctioned counts as social loss `κ` per
unit (with risk-neutral people and fines as pure transfers there is no such loss, and
`becker_maximal_fine` stands). Sources: A. M. Polinsky and S. Shavell (1979), "The Optimal
Tradeoff between the Probability and Magnitude of Fines", *American Economic Review* 69(5),
880–891 [verify]; A. M. Polinsky and S. Shavell (2000), "The Economic Theory of Public Enforcement
of Law", *Journal of Economic Literature* 38(1), 45–76 [verify]; G. J. Stigler (1970), "The Optimum
Enforcement of Laws", *Journal of Political Economy* 78(3), 526–536 [verify].

## 2. Enforcement is expensive under full compliance (`Compliance`)

| Declaration | Statement in words | Label |
|---|---|---|
| `Compliant`, `revenue`, `relation` | Nobody offends; expected fine revenue; a relationship with a formal sanction | DEFINITION |
| `compliant_iff` | Everybody complies iff every gain is at most `p·f` (the definition unfolded) | DEFINITION |
| `compliance_cost_floor` | In every feasible compliant policy fine revenue is `0`, yet the policing cost is at least `c(gᵢ/W)` for every person `i` with `0 ≤ gᵢ ≤ W`, and strictly positive if some such `gᵢ > 0` and `c 0 = 0` | PROVED |
| `relational_keeps_iff` | In a relationship worth `b` a period, cheating `b+g` once and ending it, with formal sanction `f` at probability `p`: keeping faith is optimal among all plans iff `g ≤ p·f + δb/(1-δ)` | PROVED |
| `reputation_substitutes` | If `(1-δ)g ≤ δb` no monitor is needed (`p = 0`); otherwise every feasible policy that secures honesty has `p ≥ (g - δb/(1-δ))/W > 0` and costs strictly more than `c 0` | PROVED |

NAMED PREMISE: in the relationship the partner sees a cheat at no cost. The future of a
relationship enters exactly like an expected sanction, one for one.

## 3. Informal versus formal enforcement and group size (`Dixit`)

Stylised, in the spirit of A. K. Dixit (2003), "Trade Expansion and Contract Enforcement",
*Journal of Political Economy* 111(6), 1293–1317 [verify], and A. K. Dixit (2004), *Lawlessness and
Economics: Alternative Modes of Governance*, Princeton University Press. Not Dixit's own model.
Word of a cheat reaches a member at social distance `d` with probability `φ d` (antitone, in
`[0,1]`); in a group of `n`, the next partner is any of the other `n-1`, at distances `1…n-1`.

| Declaration | Statement in words | Label |
|---|---|---|
| `community`, `Sustainable`, `reach` | The community problem; keeping faith optimal among all plans; average reach `(φ 1 + … + φ m)/m` | DEFINITION |
| `community_sustainable_iff` | Relational enforcement works iff `(1-δ)·g ≤ δ·r·b`: `δ·reach` must clear `(1-δ)g/b` | PROVED |
| `sustainable_mono` | More reach never hurts | PROVED |
| `reach_antitone` | Average reach falls as the group grows | PROVED |
| `reach_le` | With summable decay, `reach φ m ≤ (∑' φ(d+1))/m` | PROVED |
| `critical_group_size` | There is `N` with: for every `n ≥ 2`, relational enforcement works iff `n ≤ N+1` | PROVED |
| `geometric_fails_beyond` | For `φ d = λᵈ` it fails once `(n-1)(1-λ)(1-δ)g > λδb` | PROVED |
| `informalWelfare`, `formalWelfare` | Welfare `n·b` if relational enforcement works, else `0`; `n·b - F` with a paid monitor | DEFINITION |
| `formal_beats_informal_iff` | A paid monitor (cost `F ≥ 0`) strictly raises welfare iff `n > N+1` and `F < n·b`: the exact crossover | PROVED |
| `middle_band` | Beyond the critical size with `n·b ≤ F`, neither regime yields positive welfare | PROVED |

NAMED PREMISES: a cheat who is found out is excluded by everyone thereafter, and is found out with
probability equal to the average reach to the next partner (the reach computation and the
exclusion are separate modelling steps); a monitor costing `F` secures honest dealing at any group
size; when relational enforcement fails no trade occurs. THESIS: shared codes and hierarchy extend reach (they raise
`φ` at a distance, so the critical size grows); this is the link to the codes theme and is not
proved here beyond `sustainable_mono` and `reach_antitone`.

## 4. Community enforcement (`Community`)

**Greif.** A. Greif (1993), "Contract Enforceability and Economic Institutions in Early Trade: The
Maghribi Traders' Coalition", *American Economic Review* 83(3), 525–548 [verify]. Stylised version:
an honest agent earns premium `w` and stays employed; a cheat takes `α` and is dismissed; under
multilateral punishment never rehired, under bilateral punishment rehired with probability `h` per
period.

| Declaration | Statement in words | Label |
|---|---|---|
| `agent`, `rehireWeight` | The agent's problem; `δh/(1-δ(1-h))` | DEFINITION |
| `rehireWeight_eq` | The expected discount to rehiring, `∑ δ^{k+1}(1-h)^k h`, equals `δh/(1-δ(1-h))` | PROVED |
| `honest_iff` | Honesty optimal among all plans iff `(1-δ)α ≤ (1-β)w` | PROVED |
| `honest_iff_multilateral` | Minimal premium under multilateral punishment: `(1-δ)α` | PROVED |
| `honest_iff_bilateral` | Minimal premium under bilateral punishment: `(1-δ+δh)α` | PROVED |
| `premium_ratio` | Ratio multilateral/bilateral `= (1-δ)/(1-δ+δh)`, strictly below 1 for `α, δ, h > 0` | PROVED |

**Kandori.** M. Kandori (1992), "Social Norms and Community Enforcement", *Review of Economic
Studies* 59(1), 63–80 [verify]: contagion sustains cooperation in a finite randomly matched
population for patient players. This section is a four-person witness; the general case is §8.

| Declaration | Statement in words | Label |
|---|---|---|
| `dval`, `contagion4` | Discounted value; the expected payoffs of a person who defects once then follows contagion among four people matched in pairs | DEFINITION |
| `contagion4_value` | That deviation is worth `(b+g)(3+δ)/(3-δ)` | PROVED |
| `coop_value` | Cooperation forever is worth `b/(1-δ)` | PROVED |
| `contagion4_unprofitable_iff` | The deviation does not pay iff `(b+g)(3+δ)(1-δ) ≤ b(3-δ)` | PROVED (one deviation, four people; the general case is §8) |
| `contagion4_patient` | This holds for all `δ ∈ [1 - b/(2(b+g)), 1)` (`b > 0`, `g ≥ 0`): a sufficient bound, not the exact boundary (for `b = g = 1` the boundary is about `0.686`, the bound `0.75`) | PROVED |

The four-person result checks the on-path calculation against one deviation only. The
general-`N` treatment is in §8 (`Contagion`), which supersedes this witness for every deviation
of the first defector and adds the infected people's incentive.

## 5. Order without law (`Ellickson`)

R. C. Ellickson (1991), *Order without Law: How Neighbors Settle Disputes*, Harvard University
Press. A norm `N` gives member `i` payoff `b N i`; breaking it gains at most `g N i`; a member seen
breaking it is shunned (`π i` per period). Members can make budget-balanced side payments `τ`, and
a breaker may also withhold a payment due.

| Declaration | Statement in words | Label |
|---|---|---|
| `Keeps` | Member `i` keeps norm `N` with payments `τ` optimally among all plans, violations seen with probability `r` | DEFINITION |
| `transfers_exist_iff` | Budget-balanced payments leaving everyone strictly above shunning exist iff `∑π < ∑ b N` (nonempty group) | PROVED |
| `welfare_max_norm_sustainable` | If `N⋆` maximises aggregate welfare and *any* norm is supportable (`∑π < ∑ b N`), then with violations seen (`r = 1`) there are payments `τ` and `δ₀ < 1` such that every member keeps `N⋆` for all `δ ∈ [δ₀, 1)` | PROVED |
| `inefficient_norm_sustainable` | Two members, a one-period gain `1` from breaking either norm, no side payments: the lower-welfare norm is kept for `δ ∈ [1/2, 1)` when violations are seen (as is the better norm), broken for `δ < 1/2`, and broken at every `δ` when violations are never seen | ILLUSTRATION (witness) |

THESIS: Ellickson's general hypothesis that close-knit groups develop welfare-maximising norms.
What is proved is that the welfare-maximising norm is *available* to a close-knit group; the
witness shows that shunning sustains an inefficient norm by the same mechanism, so repetition and
observation do not by themselves *select* the efficient one.

## 6. Hold-up after performance (`Holdup`)

A principal (a person commissioning work) owes a contractor `P` after the work is done.

| Declaration | Statement in words | Label |
|---|---|---|
| `Accepts`, `outlay`, `offerStar`, `discount` | Contractor accepts iff `s ≥ π·P - L`; principal's expected outlay; `max 0 (π·P - L)`; `P - s⋆` | DEFINITION |
| `optimal_offer` | For `π, P, L, Lp ≥ 0`: `s⋆ = max 0 (π·P - L)` is accepted, is the least accepted offer among `s ≥ 0`, and minimises the principal's outlay over `s ≥ 0` | PROVED |
| `discount_mono`, `discount_strictMono` | The litigation discount rises with the contractor's cost of suing (strictly while `L < π·P`) | PROVED |
| `aggressive_increment` | A known readiness to litigate that adds `a` to the contractor's cost raises the discount by exactly `min a (max 0 (π·P - L))` | PROVED |
| `taintedPayoff`, `taintedValue`, `principal`, `FairOptimal` | Tainted-phase payoffs; their best value; the principal's problem; fair dealing optimal among plans of when first to underpay | DEFINITION |
| `tainted_best` | Once tainted, underpaying every uninformed contractor (when the net gain `d > 0`) is optimal among all action sequences; value `(V - ρℓ + (1-ρ)·max d 0)/(1-δ)` | PROVED |
| `fair_optimal_iff` | Fair dealing is optimal iff `(D - h)(1 - δρ) ≤ δρℓ` | PROVED |
| `underpays_iff` | Underpayment occurs iff `D > h + δρ(ℓ + D - h)`: discount > shame + reputational loss | PROVED |
| `critical_reach` | For `d > 0`: underpaying pays iff `ρ < d/(δ(d+ℓ))` | PROVED |
| `stiffing_pays_in_large_markets` | With reach averaged over social distance (`Dixit.reach`, decay in `[0,1]`, summable tail; here the chance that a given future contractor has heard), underpaying pays in every large enough market of contractors | PROVED |
| `principalOnce` | A principal who underpays once and then pays in full | DEFINITION |
| `once_then_fair_pays_iff` | Underpaying once and then reforming pays iff `d > δρℓ/(1-δ)` | PROVED |
| `once_pays_implies_habitual_pays` | For `d > 0`, if the one-shot deviation pays, so does habitual underpaying: the habitual threshold `fair_optimal_iff` is the binding one | PROVED |
| `habitual_pays_once_does_not` | At `V = 0`, `ℓ = 1`, `d = 2/5`, `ρ = δ = 1/2`: habitual underpaying pays, underpaying once then reforming does not | ILLUSTRATION (witness) |
| `shared_record_threshold` | With a shared record (`ρ = 1`), underpaying stops paying iff `d ≤ δ(d + ℓ)` | PROVED |
| `shared_record_dominates` | A principal disciplined at reach `ρ` is disciplined by a shared record | PROVED |

Model note. News of an underpayment reaches each later contractor with probability `ρ`; an
informed contractor costs the principal `ℓ` (a premium, or a refusal and the surplus lost); an
uninformed one can be underpaid again, so a tainted principal keeps underpaying. The
one-shot form, "underpaying pays iff `d > δρℓ/(1-δ)`", is `once_then_fair_pays_iff`: it is the
condition for a principal who reforms after one underpayment. Because a tainted principal does
best to keep underpaying the uninformed (`tainted_best`), the binding condition is the habitual
one, `d(1 - δρ) > δρℓ`, which holds whenever the one-shot one does
(`once_pays_implies_habitual_pays`) and also for some parameters where it does not
(`habitual_pays_once_does_not`, a witness). Shame `h` is a private cost per broken promise
(internalisation, as on the culture branch). A principal with `h = 0` is restrained only by the
litigation discount (external enforcement, which the contractor pays for) and by reach. THESIS:
shamelessness is a strategic asset when enforcement is costly. The codes theme: a shared record
(a lien registry, an association, a code of practice) sets `ρ = 1`, and `shared_record_threshold`
is the discipline it buys.

## 7. A reputation for fighting: costs, lock-in and deterrence (`Lockin`)

| Declaration | Statement in words | Label |
|---|---|---|
| `pool`, `avgQ` | Contractors accepting net pay `w` (those with `u ≤ w`); average quality | DEFINITION |
| `avg_le_of_superset` | Adding members at least as good as everyone present does not lower the average | PROVED |
| `avg_lt_of_superset` | If moreover some added member is strictly better than everyone present, the average strictly rises | PROVED |
| `pool_avg_mono` | With quality an increasing function of the outside option, the pool at lower pay has weakly lower average quality | PROVED |
| `pool_avg_strictMono` | Strictly lower when quality is strictly increasing and some contractor has `w' < u ≤ w` | PROVED |
| `uniformQ` | Average quality over `[0, w]` for quality `q₀ + κu` | DEFINITION |
| `uniform_pool_quality` | For quality `q₀ + κu` with outside options spread uniformly, the average quality of contractors with `u ∈ [0, w]` is `q₀ + κw/2` | PROVED |
| `underpay_profitable_iff` | Per hire, being known to underpay by `D` pays iff `D > θ·(Q(P) - Q(P-D))` | ILLUSTRATION (algebra) |
| `uniform_underpay_iff` | In the uniform–linear case it pays iff `θκ < 2`, for any `0 < D < P` | PROVED |
| `switchFixed`, `switchRate` | A permanent switch of policy with beliefs lagging `T` periods / updating at rate `ρ` | DEFINITION |
| `switch_value_fixed` | A fighter's switch to full pay is worth `πN/(1-δ) - (G+D)(1-δᵀ)/(1-δ)` | PROVED |
| `switch_pays_iff_fixed` | It pays iff `δᵀ(G + D) > D` (the exact `T` threshold) | PROVED |
| `fixed_absorbing` | For `D > 0` there is `T₀` beyond which it never pays | PROVED |
| `switch_value_rate` | With updating at rate `ρ` it is worth `πN/(1-δ) - (G+D)/(1-δ(1-ρ))` | PROVED |
| `switch_pays_iff_rate` | It pays iff `δρG > (1-δ)D` | PROVED |
| `rate_absorbing_low_reach`, `rate_absorbing_low_patience` | It does not pay for `ρ ≤ (1-δ)D/(δG)` or `δ ≤ D/(D+ρG)`, even when `G > 0` | PROVED |
| `fair_to_fighter_pays_iff_fixed`, `fair_to_fighter_pays_iff_rate` | A fair payer's permanent switch to underpaying pays iff `δᵀ(G+D) < D` / `δρG < (1-δ)D` | PROVED |
| `symmetric_no_hysteresis` | With one rate for losing and regaining a name, both regimes are stable iff `δρG = (1-δ)D` (knife edge) | PROVED |
| `symmetric_exactly_one` | Off the knife edge, the fair regime is stable iff the fighter regime is not | PROVED |
| `two_regimes_iff_rate` | With rate `ρL` for losing a fair name and `ρR` for shedding a fighter's, both regimes are stable iff `δρR·G ≤ (1-δ)D ≤ δρL·G` | PROVED |
| `two_regimes_iff_fixed` | With lags `TL`, `TR`: both stable iff `δ^TR(G+D) ≤ D ≤ δ^TL(G+D)` | PROVED |
| `nash_settlement` | Symmetric Nash bargaining over a transfer: `t⋆ = (dO - dP)/2` is individually rational and maximises the Nash product | PROVED |
| `fight_reputation_gain` | Adding `a` to the counterparty's litigation cost lowers the settlement by exactly `a/2` | ILLUSTRATION (algebra) |
| `netValue` | Net per-period value `m·a/2 - G` | DEFINITION |
| `net_value_uniform` | Uniform–linear case: `m·a/2 + D(1 - θκ/2)` | PROVED |

Here `πN = θQ(P) - P` (fair regime, full pool), `πF = θQ(P-D) - (P-D)` (fighter regime: residual
pool of contractors who expect to be underpaid and price it in), and `G = πN - πF`.

What the two-regime results say. The deviations considered are permanent switches of policy, with
contractors' beliefs lagging. With **symmetric** updating there is no hysteresis: the same
inequality decides both switches, so off a knife edge exactly one regime is stable
(`symmetric_no_hysteresis`, `symmetric_exactly_one`); `rate_absorbing_*` then says that fighting is the better long-run
policy, not that the fighter is trapped. Genuine lock-in (both regimes stable, the outcome set by
history) holds exactly when `δρR·G ≤ (1-δ)D ≤ δρL·G` (`two_regimes_iff_rate`; with lags,
`δ^TR(G+D) ≤ D ≤ δ^TL(G+D)`, `two_regimes_iff_fixed`). For `G > 0` and `δ > 0` the band of `D` is nonempty
only if a fair name is lost at least as fast as a fighter's is shed (`ρR ≤ ρL`), and has positive
width iff strictly faster (`width_pos_iff`, §11). NAMED PREMISES: a contractor is always found in
the pool; beliefs are fixed within a period; contractors accept iff the believed net pay is at
least their outside option, which is a best response to correct beliefs by construction. THESIS:
that a reputation for fighting, once established, is in general a stable locked-in strategy.

## 8. Contagion in a population of `N` (`Contagion`)

Kandori (1992) [verify], general form. `N` people (`N` even) matched in pairs at random each period; stage
payoffs `b` (both cooperate), `b+g` (defect on a cooperator), `0` (both defect), `-l` (sucker).
`k_t` is the number of infected people (those who have seen a defection). Its law in each period
is given by any kernel that never lowers `k` and, from `k < N`, raises it with probability at least
`p`. NAMED PREMISE: for uniform matching `p = 1/(N-1)`, because an infected person other than the
one under study always defects and meets an uninfected partner with probability
`(N-k)/(N-1) ≥ 1/(N-1)`; the matching step itself is not formalised. BRIDGE from the matching
model: a person's stage payoff is at most `(b+g)` times the probability that contagion is
incomplete.

| Declaration | Statement in words | Label |
|---|---|---|
| `drift_sum` | If `e ≥ 0` falls by at least `s_t` each period, `∑_{t<T} s_t ≤ e_0` | PROVED |
| `Kernel`, `pot`, `incomplete` | Admissible one-period law of `k`; potential `(N-k)/p`; probability that `k < N` | DEFINITION |
| `kernel_drift`, `dist_drift` | The expected potential falls by at least the probability that contagion is incomplete | PROVED |
| `exposure_bound` | `∑_{t<T} P(k_t < N) ≤ E[(N-k_0)/p]` for every horizon, whatever the person under study does | PROVED |
| `exposure_from_two`, `uniform_bound` | From at least two infected people the bound is `(N-2)/p = (N-1)(N-2)` | PROVED |
| `exposure_value` | A stream with `-l ≤ x_t ≤ (b+g)P(k_t<N)` is worth at most `(b+g)(N-1)(N-2)` for every `δ < 1` | PROVED |
| `contagion_nash` | A first defection followed by any behaviour is worth at most `b/(1-δ)` whenever `(b+g)(1+δ(N-1)(N-2))(1-δ) ≤ b` | PROVED |
| `contagion_nash_threshold` | That holds for every `δ ≥ 1 - b/((b+g)(1+(N-1)(N-2)))` (sufficient; for `N = 4` it gives `1 - b/(7(b+g))` against the sufficient bound `1 - b/(2(b+g))` proved in `contagion4_patient`, §4) | PROVED |
| `infected_defect` | An infected person who puts probability `π ≥ 1/(N-1)` on their partner being infected (NAMED PREMISE) does better defecting now and for ever than by any plan that cooperates now, whenever `l ≥ (b+g)(N-1)²(N-2)`, for every `δ < 1` | PROVED |
| `contagion_sequential` | Both incentive constraints together, for `l ≥ (b+g)(N-1)²(N-2)` and `δ ≥ 1 - b/((b+g)(1+(N-1)(N-2)))` | CONDITIONAL |

Status of Kandori's theorem: **upgraded from PROVED-WEAKER to CONDITIONAL.** Contagion has two
incentive constraints. An uninfected person has seen only mutual cooperation, a history reached
with probability one, so Bayes' rule fixes the belief that nobody is infected and the constraint
is the on-path one (`contagion_nash`, every behaviour of the first defector, including cooperating
to slow contagion). Every infected person's history contains a match that was not mutual
cooperation, so somebody else is infected (`infected_defect`). The premises of
`contagion_sequential`: the matching step (NAMED PREMISE), the payoff bound (BRIDGE), the belief
bound for the infected (NAMED PREMISE) and the one-shot deviation principle (BRIDGE, standard,
not formalised). Divergence from Kandori's headline statement: the result needs the sucker's loss `l` large
relative to `g` and `N`, as in Kandori's Theorem 1, not only `δ` close to `1`. Cooperation for all
payoffs with `δ` near `1` is Ellison (1994) [verify], which uses public randomisation; not
formalised.

## 9. Private protection (`Protection`)

Gambetta (1993), *The Sicilian Mafia: The Business of Private Protection* [verify], stylised. A
trader with goods worth `L` loses them with probability `θ` if unprotected; the state's officers
catch and restore with probability `p`; a protector (a person) lowers the theft probability to
`θ'` for a price `φ`. Goods values are spread uniformly on `[0, Λ]`; `a = (θ-θ')(1-p)Λ`,
`k = (θ-θ')Λ`, cost `c` per client.

| Declaration | Statement in words | Label |
|---|---|---|
| `Buys` | A trader buys iff the protected expected loss plus the price is at most the unprotected loss | DEFINITION |
| `buys_iff` | Equivalently iff `φ ≤ (θ-θ')(1-p)L`, the protected reduction in expected loss | PROVED |
| `uniform_demand` | The share of traders who buy at `φ ∈ [0, a]` is `1 - φ/a` | PROVED |
| `profit` | Profit `(φ-c)(1-φ/a)` | DEFINITION |
| `optimal_price` | Profit falls short of the profit at `φ* = (a+c)/2` by exactly `(φ-φ*)²/a` | PROVED |
| `optimal_profit`, `optimal_price_mem` | The maximum is `(a-c)²/(4a)`; `φ* ∈ [0, a]` when `0 ≤ c ≤ a` | PROVED |
| `demand_deriv_p` | At a fixed price, `∂demand/∂p = -φ/(k(1-p)²)` | PROVED |
| `bestProfit` | The optimal profit `(a-c)²/(4a)` as a function of `p` | DEFINITION |
| `profit_deriv_p` | Its derivative in `p` is `-k(a²-c²)/(4a²)` | PROVED |
| `profit_deriv_neg`, `profit_strictAnti_p` | Negative while `0 ≤ c < a`; optimal profit strictly falls as `p` rises | PROVED |
| `price_deriv_p` | The optimal price falls at rate `k/2` | PROVED |

THESIS: a protector has a standing material interest in keeping the state's detection rate low,
for instance by corrupting or intimidating its officers. The theorems give only the direction and
size of the incentive.

## 10. A constitution with deposal (`Constitution`)

Leeson (2007), "An-arrgh-chy: the law and economics of pirate organization", *Journal of
Political Economy* 115 [verify], stylised. A crew elects a captain who allocates the take. He draws
`w` a period, an ordinary hand `s`; abuse yields `G` more a period. Under a written constitution
abuse is found out with probability `d` and, if the crew votes, a majority deposes him; each of the
`n` hands bears voting cost `κ` and loses `G/n` a period to abuse. The captain's problem runs on
the shared engine (§0) with break payoff `w + G + δqs/(1-δ)` and continuation weight `δ(1-q)`.

| Declaration | Statement in words | Label |
|---|---|---|
| `captain` | The captain's keep-or-break problem with deposal probability `q` | DEFINITION |
| `captain_keeps_iff` | Abuse is unprofitable over every plan iff `(1-δ)G ≤ δq(w-s)`: the gain is no more than the deposal probability times the discounted premium of office | PROVED |
| `no_check_abuse_pays` | With no check (`q = 0`) abuse pays for every `G > 0` | PROVED |
| `no_premium_no_discipline` | If office carries no premium (`w ≤ s`) deposal deters nothing | PROVED |
| `restraint_needs_check_and_premium` | If `G > 0` and the captain keeps faith, then `q > 0` and `s < w` | PROVED |
| `VoteCredible` | A hand votes iff the saving from deposal covers his voting cost (NAMED PREMISE: he treats his vote as decisive) | DEFINITION |
| `vote_credible_iff` | Equivalently iff `κ(1-δ)n ≤ δG` | PROVED |
| `deposal` | Deposal probability `d` if the vote is credible, else `0` | DEFINITION |
| `constitution_band` | With voting costs and `s ≤ w` the captain is restrained iff `G ≤ 0`, or `κ(1-δ)n ≤ δG` and `(1-δ)G ≤ δd(w-s)` | PROVED |

The band: abuse too petty to be worth a vote goes unchecked, and abuse too large for the premium
of office goes unchecked. NAMED PREMISES: a symmetric crew votes together, so a credible vote is a
majority; each hand treats his vote as decisive (free-riding among voters is not modelled). THESIS: where formal law is absent, persons who must cooperate write their own checks on
the powers they delegate, and those checks work only within the band set by the premium of office,
the chance abuse is detected and the cost of acting on it.

## 11. Asymmetric trust (`Trust`)

Linear model: standing falls by `ρL` after a bad act and rises by `ρR` after a good act,
`ρL > ρR > 0`.

| Declaration | Statement in words | Label |
|---|---|---|
| `standing` | Standing after `bad` bad and `good` good acts | DEFINITION |
| `undo_iff`, `undo_count` | After one bad act, `m` good acts restore standing iff `m ≥ ρL/ρR`; the least whole number is `⌈ρL/ρR⌉` | PROVED |
| `undo_needs_two` | With `ρR < ρL`, one good act never undoes one bad act | PROVED |
| `expectedStanding` | Expected standing after one bad act and `m` acts each good with probability `π` (linearity of expectation is built into the definition) | DEFINITION |
| `expected_undo_iff` | Expected standing recovers iff `ρL ≤ m(πρR - (1-π)ρL)` | ILLUSTRATION (unfolding) |
| `expected_undo_certain` | At `π = 1` this is the deterministic count | ILLUSTRATION (algebra) |
| `breakeven_share`, `breakeven_gt_half_iff` | Expected standing does not fall iff the share of good acts is at least `ρL/(ρL+ρR)`, which exceeds `1/2` iff `ρL > ρR` | PROVED |
| `hysteresis_band` | In the lock-in model of §7, both regimes are stable iff `D ∈ [δρR·G/(1-δ), δρL·G/(1-δ)]` | ILLUSTRATION (restates `two_regimes_iff_rate`) |
| `hysteresis_width` | The band has length `δ(ρL-ρR)G/(1-δ)` | PROVED |
| `width_undo_ratio` | Which equals `δρR·G·(ρL/ρR - 1)/(1-δ)` | ILLUSTRATION (algebra) |
| `width_pos_iff` | The width is positive iff `ρR < ρL` | PROVED |

NAMED PREMISE: the belief-updating rates of §7 are identified with the per-act trust increments.
At fixed `ρR` the width of the hysteresis band is proportional to the undo ratio minus one. THESIS: asymmetry
in how fast trust is lost and regained is enough on its own to make a bad reputation sticky.

## 12. Corruptible enforcers (`Corruption`)

Becker and Stigler (1974) [verify]; Mookherjee and Png (1995) [verify]; stylised. An offender
caught by an enforcer pays the fine `F` if reported or a bribe `B` if the enforcer takes it. The
enforcer earns `w` against an outside wage `u`; a bribe-taker is found out with probability `q`
per period and dismissed. NAMED PREMISE: a bribe `B` is on offer every period. His problem is the
captain's problem of §10 with gain `B`, so his reservation bribe is `k = δq(w-u)/(1-δ)`.

| Declaration | Statement in words | Label |
|---|---|---|
| `reservation`, `Takes` | Reservation bribe; the enforcer takes `B` if refusing for ever is not optimal | DEFINITION |
| `takes_iff` | He takes `B` iff `k < B` | PROVED |
| `Agreeable` | `k < B ≤ F`: the enforcer takes it and the offender prefers it to the fine | DEFINITION |
| `range_nonempty_iff` | Bribery occurs iff the bribe range is nonempty, iff `k < F` | PROVED |
| `nashBribe` | The equal-split bribe `B* = (k+F)/2` | DEFINITION |
| `nash_bribe` | `B*` maximises `(B-k)(F-B)` | PROVED |
| `nash_bribe_mem` | For `0 ≤ k < F`, `B*` is agreeable and lies in `[0, F)` | PROVED |
| `Deterred`, `payment` | Deterred iff gain `≤ p·payment`; payment `B*` under bribery, else `F` | DEFINITION |
| `deterred_corrupt_iff` | When bribery occurs, deterrence under corruption equals deterrence by an honest fine `B*` | PROVED |
| `corruption_dilutes` | With `p > 0` and `k < F`, some offender deterred by an honest fine `F` is not deterred under corruption | PROVED |
| `efficiency_wage_iff` | The enforcer refuses every bribe in `[0, F]` iff `(1-δ)F ≤ δq(w-u)` | PROVED |
| `efficiency_wage_form` | With `δq > 0`, iff `w ≥ u + (1-δ)F/(δq)` | PROVED |

The bribe range is half-open because an enforcer indifferent between taking and refusing is
taken to refuse. THESIS: a premium enforcers stand to lose substitutes for watching them, and the
premium needed scales with the fine they collect.

## 13. Crackdowns and displacement (`Displacement`)

Two sites; total enforcement `E` split `e` and `1-e`. With `n_i` offenders at site `i` the
marginal return is `a - c·n_i - d·E_i`, `c, d > 0`; offenders are mobile with outside option `u`;
`A = a - u`. NAMED PREMISE: both sites are active (interior equilibrium).

| Declaration | Statement in words | Label |
|---|---|---|
| `Equilibrium` | The marginal return equals `u` at both sites | DEFINITION |
| `equilibrium_iff` | `n_i = (A - d·E_i)/c` | PROVED |
| `gap` | `n_1 - n_2 = dE(1-2e)/c` | PROVED |
| `more_at_less_enforced` | `n_1 > n_2` iff `e < 1/2` | PROVED |
| `share` | Site 1's share of offending is `(A - d·e·E)/(2A - dE)` | PROVED |
| `share_strictAnti` | The share strictly falls as `e` rises (when `2A > dE`) | PROVED |
| `full_displacement` | Moving share `Δ` of enforcement to site 1 lowers its offending by `dEΔ/c` and raises site 2's by the same | PROVED |
| `total` | Total offending is `(2A - dE)/c`, independent of `e` | PROVED |
| `total_falls_iff` | Total offending falls iff total enforcement `E` rises | PROVED |

Displacement is complete here because the return falls linearly and offenders move freely; with
imperfect mobility or site-specific opportunities it would be partial. THESIS: a crackdown that
only reallocates officers moves offending without reducing it.

## 14. Plea bargaining as screening (`Plea`)

After the screening literature, e.g. Grossman and Katz (1983) [verify]; stylised. Offer `s`
against trial sentence `S > 0`; conviction probability `π_g` (guilty) and `π_i` (innocent),
`π_i < π_g`; risk-neutral defendants accept iff `s ≤ π·S` (ties accept). The prosecutor is a
person; NAMED PREMISE: his payoff is the expected sentence imposed less `κ ≥ 0` per trial, with a
share `θ` of defendants guilty.

| Declaration | Statement in words | Label |
|---|---|---|
| `Accepts` | A defendant accepts iff `s ≤ π·S` | DEFINITION |
| `separates_iff` | The guilty accept and the innocent reject iff `π_i S < s ≤ π_g S` | PROVED |
| `separating_offer_exists` | That region is nonempty when `S > 0`, `π_i < π_g` | PROVED |
| `innocent_pleads` | For `s ≤ π_i S` both types accept: false convictions by plea | PROVED |
| `payoff` | The prosecutor's expected payoff per defendant from offer `s` | DEFINITION |
| `payoff_pool`, `payoff_sep` | Pooling offer `π_i S` earns `π_i S`; separating offer `π_g S` earns `θπ_g S + (1-θ)(π_i S - κ)` | PROVED |
| `prosecutor_best` | No offer earns more than the better of the two | PROVED |
| `pooling_preferred_iff` | Pooling earns strictly more iff `θ(π_g - π_i)S < (1-θ)κ` | PROVED |

THESIS: when trials are costly relative to the evidential gap between guilty and innocent
defendants, a prosecutor who weighs sentences against trial costs is drawn to offers innocent
people accept. Risk aversion, which would widen the pooling region, is not modelled.

## 15. The cost of a criminal record (`Record`)

A stated model. A record lowers legal wages by `r`. A person with a record and per-period gain `y`
from offending, facing expected sanction `σ`, reoffends iff `y > w - r + σ`. A record kept `T`
years gives social loss `L(T) = -α(1 - e^{-λT}) + βT`. NAMED PREMISES: the deterrence benefit is
`θ` times the present value of the record's wage loss, so `α = θr/λ`; each year of record costs
`β > 0` in extra reoffending.

| Declaration | Statement in words | Label |
|---|---|---|
| `Reoffends` | Reoffend iff `y > w - r + σ` | DEFINITION |
| `recid_threshold_strictAnti` | The threshold strictly falls as `r` rises | ILLUSTRATION (algebra) |
| `reoffends_mono` | Anyone who reoffends at penalty `r` also reoffends at a larger one | PROVED |
| `recid_uniform` | With gains uniform on `[0, Y]`, the share who reoffend is `1 - (w - r + σ)/Y` | ILLUSTRATION (algebra) |
| `loss`, `optLength` | `L(T)`; `T* = log(αλ/β)/λ` | DEFINITION |
| `record_optimum` | If `β < αλ`, `T* > 0` and `L(T*) ≤ L(T)` for every `T` | PROVED |
| `record_corner` | If `β ≥ αλ`, no record (`T = 0`) is optimal among `T ≥ 0` | PROVED |
| `optimum_rises_with_r` | With `α = θr/λ`, `T* = log(θr/β)/λ`, strictly increasing in `r` at fixed `β` | PROVED |

In this model `β` itself rises with `r` (more people with records reoffend), which pulls `T*` the
other way; the net effect of `r` on `T*` is not settled. THESIS: a record deters only through a
loss that discounting caps, while the cost of blocked reintegration grows with every year it is
kept; hence a finite optimal length.

---

## Failures and limits

- Kandori (§8): CONDITIONAL on the uniform-matching probability bound and the belief bound (NAMED
  PREMISES), the payoff bound and the one-shot deviation principle (BRIDGES). It needs `l` large;
  the all-payoffs version (Ellison 1994, public randomisation) is not formalised. The patience
  threshold is sufficient, not sharp.
- One-shot deviation principle with random waiting times: not formalised (§0).
- Two regimes (§7): with symmetric belief updating the model has no hysteresis
  (`symmetric_no_hysteresis`); lock-in needs asymmetric updating. Only permanent switches of
  policy are considered as deviations, not intermittent ones.
- Hold-up reach threshold (§6): the one-shot threshold is proved
  (`once_then_fair_pays_iff`) but is not the binding one in this model.
- Trust (§11): "the expected number of good acts to undo a bad act" is given only as the
  deterministic count `⌈ρL/ρR⌉` plus a condition on expected standing; the expected hitting time of
  the random walk is not proved.
- Constitution (§10): voters are pivotal by premise; free-riding and the majority rule are not
  modelled.
- Corruption (§12): one enforcer and one superior; collusion between levels and the superior's
  own incentives are not modelled.
- Displacement (§13): interior equilibria only; displacement is complete by the linear form.
- Plea (§14): risk-neutral defendants; the prosecutor's objective is a premise.
- Record (§15): the record length model is a stated one, not drawn from the literature.
- Citations marked `[verify]` have not been checked against the primary source.
