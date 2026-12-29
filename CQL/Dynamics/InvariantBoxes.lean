module

public import CQL.Math.InvariantTangents
public import CQL.Dynamics.NormalizedChainSets
public import CQL.Dynamics.JointChainSets
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Compact containers for the original dynamics

December C.3, lines 3730–3771. Uniformity here is across compact
invariant chain sets. No uniform entry time is required from arbitrary
initial valuations. The trajectory convergence argument applies the
containers directly to each nonempty compact limit set.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Set
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity}

/-- In a normalized chain set every coordinate is between its own
extremal conditional means, also for a collapsed coordinate. -/
theorem normalized_box {K : Set (Valuation S)} (hK : IsNormalizedChainSet T β K) :
    K ⊆ payoffBox T := by
  have ht : TangentOn (normalizedDrift T β) K :=
    tangent_of_invariant hK.invariant (fun x _ => normalizedFlow_trajectory T β x)
  intro x hx
  have he (s : S) : x s ∈ Icc (payoffMin T s) (payoffMax T s) := by
    refine ht.range_bound hK.compact (f := fun z => z s)
      (df := fun z => normalizedDrift T β z s) (continuous_apply s).continuousOn
      (fun _ _ _ _ h => hasDerivAt_pi.mp h s) ?_ hx
    intro z _ h
    have hz := assessment_mem_payoffBox T β z
    rw [← sub_eq_zero.mp (show assessment T β z s - z s = 0 from h)]
    exact ⟨hz.1 s,hz.2 s⟩
  exact ⟨fun s => (he s).1,fun s => (he s).2⟩

theorem joint_box {K : Set (Valuation S × Valuation S)} (hK : IsJointChainSet T β K)
    {x : Valuation S × Valuation S} (hx : x ∈ K) : x.1 ∈ payoffBox T := by
  have ht : TangentOn (jointDrift T β) K :=
    tangent_of_invariant hK.invariant (fun _ h => (jointFlow_trajectory T β (hK.domain h)).2)
  have he (s : S) : x.1 s ∈ Icc (payoffMin T s) (payoffMax T s) := by
    refine ht.range_bound hK.compact (f := fun z => z.1 s)
      (df := fun z => (jointDrift T β z).1 s)
      ((continuous_apply s).comp continuous_fst).continuousOn
      (fun _ _ _ _ h => hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt 0 h) s) ?_ hx
    intro z hz h
    have ha := assessment_mem_payoffBox T β z.1
    have hp := div_pos (propensity_pos T β z.1 s) ((hK.domain hz).2.1 s)
    have hzero : propensity T β z.1 s / z.2 s * (assessment T β z.1 s - z.1 s) = 0 := h
    rw [← sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne')]
    exact ⟨ha.1 s,ha.2 s⟩
  exact ⟨fun s => (he s).1,fun s => (he s).2⟩

theorem frequency_bounds {K : Set (Valuation S × Valuation S)} (hK : IsJointChainSet T β K)
    (s : S) {a : ℝ} (ha : ∀ z ∈ K, a ≤ propensity T β z.1 s)
    {x : Valuation S × Valuation S} (hx : x ∈ K) : x.2 s ∈ Icc a 1 := by
  have ht : TangentOn (jointDrift T β) K :=
    tangent_of_invariant hK.invariant (fun _ h => (jointFlow_trajectory T β (hK.domain h)).2)
  refine ht.range_bound hK.compact (f := fun z => z.2 s)
    (df := fun z => (jointDrift T β z).2 s)
    ((continuous_apply s).comp continuous_snd).continuousOn
    (fun _ _ _ _ h => hasDerivAt_pi.mp (hasFDerivAt_snd.comp_hasDerivAt 0 h) s) ?_ hx
  intro z hz h
  rw [← sub_eq_zero.mp (show propensity T β z.1 s - z.2 s = 0 from h)]
  exact ⟨ha z hz,propensity_le_one T β _ _⟩

end CQL.Isolation
