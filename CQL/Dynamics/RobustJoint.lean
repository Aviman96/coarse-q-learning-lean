module

public import CQL.Dynamics.RobustNormalized
public import CQL.Dynamics.OneClassChainSet

/-!
# Robustness on the physical joint state space

December C.3, second convergence assertion. The actual forward flow
lives on valuations and the positive frequency simplex. The open set
used for the derivative estimate allows arbitrary positive frequencies.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Filter Set Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity}

theorem robust_joint (h : ConstantCompetitivePayoffs T) (hr : Regular T β) :
    ∀ᶠ q in 𝓝 T.parameters.payoff, ∀ K, IsJointChainSet (changePayoff T q) β K →
      ∃ v, IsSVE (changePayoff T q) β v ∧ K = {(v,propensity T β v)} := by
  obtain ⟨D,hD,hsub,hk⟩ := joint_container T β
  let U := (univ : Set (Valuation S)) ×ˢ positiveFrequencyDomain S
  have ho : IsOpen U := isOpen_univ.prod (isOpen_positiveFrequencyDomain S)
  have hu : jointStateDomain S ⊆ U :=
    fun z hz => ⟨mem_univ _,mem_positiveFrequencyDomain.mpr hz.2.1⟩
  have near : ∀ᶠ q in 𝓝 T.parameters.payoff,
      ∀ K, Inside D (jointFlow (changePayoff T q) β) K → K.Subsingleton := by
    refine chain_robust (F := fun q => jointDrift (changePayoff T q) β)
      (Φ := fun q => jointFlow (changePayoff T q) β)
      hD ho (hsub.trans hu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro q z hz
      exact ((contDiffOn_jointDrift _ _).contDiffAt (ho.mem_nhds hz)).of_le (by simp)
    · intro L hl hc ε he
      obtain ⟨δ,hd,hδ⟩ := joint_C1 T β hc (fun _ hx => (hl hx).2) he
      filter_upwards [Metric.ball_mem_nhds T.parameters.payoff hd] with q hq
      exact hδ q (by rw [← dist_eq_norm]; exact hq)
    · exact (jointFlow_continuousOn T β).mono (prod_mono (Subset.refl _) hsub)
    · exact fun _ _ hx => jointFlow_zero _ _ (hsub hx)
    · exact fun _ _ hx _ ht _ hs => jointFlow_add _ _ (hsub hx) ht hs
    · exact fun _ _ hx => (jointFlow_trajectory _ _ (hsub hx)).2
    · exact fun _ hx _ ht => hu (jointFlow_mem T β (hsub hx) ht)
    · intro L hL
      have hK : IsJointChainSet T β L :=
        ⟨hL.nonempty,hL.compact,hL.sub.trans hsub,hL.invariant,hL.chain⟩
      obtain ⟨v,hv,he⟩ := Competitive.joint_chain h hK
      exact ⟨_,he,ambient_hyperbolic hv (regular_hyperbolic T β v h (hr v hv)).1⟩
  filter_upwards [near,Metric.ball_mem_nhds T.parameters.payoff (show (0:ℝ) < 1 from one_pos)]
    with q hq h1
  intro K hK
  have hs := hk q (by rw [← dist_eq_norm]; exact h1) K hK
  have he := hq K ⟨hK.nonempty,hK.compact,hs,hK.invariant,hK.chain⟩
  exact hK.eq_singleton_of_constant_valuation
    (fun _ hx _ hy => congrArg Prod.fst (he hx hy))

end CQL.Isolation
