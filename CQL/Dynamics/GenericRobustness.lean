module

public import CQL.Dynamics.PayoffRobustness

/-!
# Generic robustness of the original deterministic dynamics

December Main, line 667. The generic parameter is restricted to the
constant-competitive family at fixed menu probabilities and sensitivity.
The perturbation then ranges over all conditional-mean tables on the
given support.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Isolation Set MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S]

def RobustAt (T : ReducedTree S) (β : Sensitivity) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q : Incidence T.support → ℝ,
    ‖q - T.parameters.payoff‖ < ε → PointConvergent (changePayoff T q) β

theorem robust_of_regular {T : ReducedTree S} {β : Sensitivity}
    (hc : ConstantCompetitivePayoffs T) (hr : PrintedRegular T β) : RobustAt T β := by
  obtain ⟨ε,he,h⟩ := Metric.mem_nhds_iff.mp (payoff_convergence T β hc hr)
  exact ⟨ε,he,fun _ hq => h (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))⟩

theorem generic_robustness (β : Sensitivity) (H : MenuSupport S)
    (m : PositiveSimplex (Menu H)) :
    let P := constant H
    let G := {p : P.space | RobustAt (P.tree (m,p)) β}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  have hs : {p : (constant H).space | PrintedRegular ((constant H).tree (m,p)) β} ⊆
      {p : (constant H).space | RobustAt ((constant H).tree (m,p)) β} :=
    fun p hp => robust_of_regular (constant_tree H (m,p)) hp
  obtain ⟨hr,ha⟩ := fixed_payoff_regularity β H m
  exact ⟨mem_of_superset hr hs,fun μ _ => (ha μ).mono (fun _ hp => hs hp)⟩

end CQL.Regularity
