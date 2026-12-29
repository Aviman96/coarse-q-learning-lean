module

public import CQL.Dynamics.JointChainSets
public import CQL.Dynamics.OneClassConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One possibly varying assessment on the joint limit set

December 24, Appendix C.5, lines 3957–3980, physical pp. 76–77.
Only constancy on the invariant set is needed to eliminate a coordinate.
The scalar analytic function itself is defined on the entire real line.
-/

@[expose] public section
noncomputable section
open Set

namespace CQL.IsJointChainSet
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  {p : Valuation S × Valuation S}

private theorem eq_zero_of_relaxation (hK : IsJointChainSet T β K)
    {e : Valuation S × Valuation S → ℝ} (he : ContinuousOn e K)
    (hd : ∀ z ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => e (jointFlow T β s z))
      (0 - e (jointFlow T β t z)) (Ici 0) t) (hp : p ∈ K) : e p = 0 := by
  refine hK.eq_zero_of_decay he (fun z hz => ?_) hp
  have h (u : ℝ) (hu : u ∈ Icc 0 1) := (hd z hz u hu.1).mono
    (Icc_subset_Ici_self : Icc (0:ℝ) 1 ⊆ Ici 0)
  simpa [jointFlow_zero T β (hK.domain hz)] using
    relaxation_integral_eq (f := fun _ => 0) h continuousOn_const (t := 1) ⟨zero_le_one,le_rfl⟩

/-- The error multiplied by the historical frequency decays at unit rate.
The hypothesis is local to the invariant set, as needed also in C.6. -/
theorem valuation_eq_of_constant_assessment (hK : IsJointChainSet T β K) {i : S} {c : ℝ}
    (hc : ∀ z ∈ K, assessment T β z.1 i = c) (hp : p ∈ K) : p.1 i = c := by
  let e (z : Valuation S × Valuation S) := z.2 i * (z.1 i - c)
  have he : e p = 0 := by
    refine hK.eq_zero_of_relaxation (by unfold e; fun_prop) ?_ hp
    intro z hz t ht
    obtain ⟨hv,hx⟩ := jointTrajectory_deriv_coords (jointFlow_trajectory T β (hK.domain hz)).2 ht i
    apply (hx.mul (hv.sub_const c)).congr_deriv
    dsimp [e]
    have hmem := hK.flow_mem hz ht
    rw [hc _ hmem]
    field_simp [((hK.domain hmem).2.1 i).ne']
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ((hK.domain hp).2.1 i).ne')

/-- With constant valuations, equality invariance pins each historical
frequency to the corresponding propensity. The sole valuation is an SVE. -/
theorem eq_singleton_of_constant_valuation (hK : IsJointChainSet T β K)
    (hv : ∀ y ∈ K, ∀ z ∈ K, y.1 = z.1) :
    ∃ v, IsSVE T β v ∧ K = {(v, propensity T β v)} := by
  obtain ⟨q,hq⟩ := hK.nonempty
  have fixed : IsSVE T β q.1 := by
    funext i
    exact hK.valuation_eq_of_constant_assessment (fun z hz => by rw [hv z hz q hq]) hq
  have eq (z) (hz : z ∈ K) : z = (q.1, propensity T β q.1) := by
    refine Prod.ext (hv z hz q hq) (funext fun i => sub_eq_zero.mp ?_)
    let e (w : Valuation S × Valuation S) := w.2 i - propensity T β q.1 i
    refine hK.eq_zero_of_relaxation (e := e) (by unfold e; fun_prop) ?_ hz
    intro w hw t ht
    have hx := (jointTrajectory_deriv_coords (jointFlow_trajectory T β (hK.domain hw)).2 ht i).2
    apply (hx.sub_const (propensity T β q.1 i)).congr_deriv
    dsimp [e]
    rw [hv _ (hK.flow_mem hw ht) q hq]
    ring
  exact ⟨q.1,fixed,Subset.antisymm (fun z hz => mem_singleton_iff.mpr (eq z hz))
    (singleton_subset_iff.mpr (eq q hq ▸ hq))⟩

/-- C.5 for compact invariant internally chain transitive sets of the
actual joint field. A constant target at the distinguished class is allowed. -/
theorem eq_singleton_of_oneClass (hK : IsJointChainSet T β K)
    (hc : ∃ j : S, ∀ i ≠ j, ∃ d : ℝ, ∀ z ∈ K, assessment T β z.1 i = d) :
    ∃ v, IsSVE T β v ∧ K = {(v, propensity T β v)} := by
  obtain ⟨j,hc⟩ := hc
  obtain ⟨p,hp⟩ := hK.nonempty
  have line (z) (hz : z ∈ K) : z.1 = Function.update p.1 j (z.1 j) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    rw [Function.update_of_ne hi]
    obtain ⟨d,hd⟩ := hc i hi
    exact (hK.valuation_eq_of_constant_assessment hd hz).trans
      (hK.valuation_eq_of_constant_assessment hd hp).symm
  let u (z : Valuation S × Valuation S) := z.1 j
  let k (z : Valuation S × Valuation S) := propensity T β z.1 j / z.2 j
  let du (z : Valuation S × Valuation S) := k z * (assessment T β z.1 j - u z)
  have pos (z) (hz : z ∈ K) : 0 < k z := div_pos (propensity_pos T β _ _) ((hK.domain hz).2.1 j)
  have along (z) (hz : z ∈ K) {c : ℝ} (he : u z = c) :
      du z = k z * oneClassField T β j p.1 c := by
    unfold du oneClassField
    rw [he, ← show z.1 = Function.update p.1 j c from he ▸ line z hz]
  have dense := dense_ne_zero_of_analytic (analytic_oneClassField T β j p.1)
    (oneClassField_ne_zero T β j p.1)
  have unique (y) (hy : y ∈ K) (z) (hz : z ∈ K) : u y = u z := by
    refine hK.scalar_eq_of_contact (du := du) (by unfold u; fun_prop)
      (fun w hw t ht => (jointTrajectory_deriv_coords (jointFlow_trajectory T β (hK.domain hw)).2 ht j).1)
      dense ?_ hy hz
    intro c hne
    rcases lt_or_gt_of_ne hne with hn | hpos
    · exact Or.inl fun w hw he => (along w hw he).trans_lt (mul_neg_of_pos_of_neg (pos w hw) hn)
    · exact Or.inr fun w hw he => (mul_pos (pos w hw) hpos).trans_eq (along w hw he).symm
  refine hK.eq_singleton_of_constant_valuation (fun y hy z hz => ?_)
  exact (line y hy).trans ((congrArg (Function.update p.1 j) (unique y hy z hz)).trans (line z hz).symm)

end CQL.IsJointChainSet
