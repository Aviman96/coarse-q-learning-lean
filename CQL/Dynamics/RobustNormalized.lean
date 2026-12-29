module

public import CQL.Math.ChainRobustness
public import CQL.Dynamics.PerturbationContainers
public import CQL.Dynamics.CompetitiveAllLevels
public import CQL.Dynamics.AmbientHyperbolicity

/-!
# Robustness of the normalized competitive flow

December C.3, first convergence assertion. The perturbation may split
competitive means. Vanishing singleton probabilities and degenerate
payoff coordinates require no exception.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Filter Set Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity}

theorem robust_normalized (h : ConstantCompetitivePayoffs T) (hr : Regular T β) :
    ∀ᶠ q in 𝓝 T.parameters.payoff, ∀ K, IsNormalizedChainSet (changePayoff T q) β K →
      ∃ v, IsSVE (changePayoff T q) β v ∧ K = {v} := by
  let V := container T
  have hc := compact_container T
  have near : ∀ᶠ q in 𝓝 T.parameters.payoff,
      ∀ K, Inside V (normalizedFlow (changePayoff T q) β) K → K.Subsingleton := by
    refine chain_robust (F := fun q => normalizedDrift (changePayoff T q) β)
      (Φ := fun q => normalizedFlow (changePayoff T q) β)
      hc isOpen_univ (subset_univ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun q x _ => (contDiff_normalizedDrift _ _).contDiffAt.of_le (by simp)
    · intro L _ hl ε he
      obtain ⟨δ,hd,hδ⟩ := normalized_C1 T β hl he
      filter_upwards [Metric.ball_mem_nhds T.parameters.payoff hd] with q hq
      exact hδ q (by rwa [← dist_eq_norm])
    · exact normalizedFlow_continuousOn_of_mapsTo T β hc (invariant_container T β)
    · exact fun _ x _ => normalizedFlow_zero _ _ x
    · exact fun _ x _ _ ht _ hs => normalizedFlow_add _ _ x ht hs
    · exact fun _ x _ => normalizedFlow_trajectory _ _ x
    · exact fun _ _ _ _ => mem_univ _
    · intro L hL
      have hk : IsNormalizedChainSet T β L :=
        ⟨hL.nonempty,hL.compact,hL.invariant,hL.chain⟩
      obtain ⟨v,hv,he⟩ := Competitive.normalized_chain h hk
      refine ⟨v,he,?_⟩
      change HyperbolicSpectrum (complexCharacteristicRoots (fderiv ℝ (normalizedDrift T β) v).toLinearMap)
      rw [fderiv_normalizedDrift_eq_normalizedJacobian]
      exact (regular_hyperbolic T β v h (hr v hv)).1
  filter_upwards [near,Metric.ball_mem_nhds T.parameters.payoff (show (0:ℝ) < 1 from one_pos)]
    with q hq h1
  intro K hK
  apply hK.eq_singleton_of_subsingleton
  apply hq
  refine ⟨hK.nonempty,hK.compact,?_,hK.invariant,hK.chain⟩
  exact (normalized_box hK).trans (box_subset T (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp h1).le))

end CQL.Isolation
