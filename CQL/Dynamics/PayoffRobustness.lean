module

public import CQL.Dynamics.RobustJoint
public import CQL.Equilibrium.ContinuationDimensions

/-!
# Robustness to payoff heterogeneity

December C.3, pp. 73–74. For each fixed sensitivity and menu law a
single positive perturbation radius works simultaneously for the count,
both dimensions under the two flows and convergence from every allowed
initial condition. The companion theorem `fixed_payoff_regularity`
supplies the separate assertion on genericity in the restricted family.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Isolation Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

theorem payoff_convergence (hc : ConstantCompetitivePayoffs T) (hr : PrintedRegular T β) :
    ∀ᶠ q in 𝓝 T.parameters.payoff, PointConvergent (changePayoff T q) β := by
  have h := (printed_iff _ _).mp hr
  filter_upwards [robust_normalized hc h,robust_joint hc h] with q hn hj
  apply pointConvergent_of_trajectories
  · intro v hv
    obtain ⟨p,hp,he⟩ := hn _ hv.isNormalizedChainSet
    exact ⟨p,hp,hv.tendsto_of_realTimeLimits_eq_singleton he⟩
  intro z hz
  obtain ⟨p,hp,he⟩ := hj _ hz.isJointChainSet
  exact ⟨p,hp,hz.tendsto_of_realTimeLimits_eq_singleton he⟩

theorem payoff_robustness (hc : ConstantCompetitivePayoffs T) (hr : PrintedRegular T β) :
    FiniteHyperbolic T β ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ b : ↥(sveSet T β) → (Incidence T.support → ℝ) → Valuation S,
      (∀ i, b i T.parameters.payoff = i) ∧
      (∀ i, AnalyticOnNhd ℝ (b i) {q | ‖q - T.parameters.payoff‖ < ε}) ∧
      ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < ε →
        let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
        Function.Injective (fun i => b i q) ∧ range (fun i => b i q) = sveSet Q β ∧
        range (fun i => (b i q,propensity Q β (b i q))) =
          {z | z ∈ jointStateDomain S ∧ jointDrift Q β z = 0} ∧
        PrintedRegular Q β ∧ FiniteHyperbolic Q β ∧ (sveSet Q β).ncard = (sveSet T β).ncard ∧
        (∀ i, SameDimensions Q β (b i q) T β i) ∧ PointConvergent Q β := by
  obtain ⟨hf,ε,he,b,_,hb,_,_,ha,_,hd⟩ := payoff_dimensions T β hc hr
  obtain ⟨δ,hδ,hl⟩ := Metric.mem_nhds_iff.mp (payoff_convergence T β hc hr)
  refine ⟨hf,min ε δ,lt_min he hδ,b,hb,?_,?_⟩
  · intro i q hq
    apply ha i q
    change ‖q - T.parameters.payoff‖ < min ε δ at hq
    exact hq.trans_le (min_le_left _ _)
  intro q hq
  obtain ⟨hε,hδ⟩ := lt_min_iff.mp hq
  obtain ⟨_,hi,heq,hj,hp,hf',hn,hs⟩ := hd q hε
  exact ⟨hi,heq,hj,hp,hf',hn,hs,hl (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))⟩

end CQL.Regularity
