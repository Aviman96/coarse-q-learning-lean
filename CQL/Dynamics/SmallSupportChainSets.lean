module

public import CQL.Dynamics.OneClassChainSet
public import CQL.Dynamics.FourAlternatives
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Small physical supports and the joint chain sets

December 24, Appendix C, lines 4102–4107, physical p. 78.
With two classes, both targets can vary. The binary residual identities
reduce the joint set to a scalar frequency problem even in that case.
-/

@[expose] public section
noncomputable section
open Set

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}

/-- In a binary system the first historical frequency determines both
valuations on the invariant set. Its drift is nonzero at every attained
level outside the finite set of first frequencies of equilibria. -/
private theorem IsJointChainSet.eq_singleton_binary (hK : IsJointChainSet T β K) (h : TwoClasses S) :
    ∃ v, IsSVE T β v ∧ K = {(v, propensity T β v)} := by
  let x (z : Valuation S × Valuation S) := z.2 h.first
  let dx (z : Valuation S × Valuation S) := propensity T β z.1 h.first - x z
  let levels := (fun p => propensity T β p h.first) '' {p | IsSVE T β p}
  have finite : levels.Finite := (h.finite_equilibria T β).image _
  have recover (z) (hz : z ∈ K) : z.1 = h.valuationAt T 0 (x z) := by
    have plane : binaryResidual T z = 0 := by
      funext i
      refine hK.eq_zero_of_decay (u := fun y => binaryResidual T y i)
        (by unfold binaryResidual; fun_prop) ?_ hz
      intro y hy
      simpa only [jointFlow_zero T β (hK.domain hy)] using
        h.residual_formula T β (jointFlow_trajectory T β (hK.domain hy)) i zero_le_one
    exact (h.valuation_eq T (hK.domain hz).2).trans (by rw [plane])
  have contact (z) (hz : z ∈ K) {r : ℝ} (he : x z = r) :
      dx z = propensity T β (h.valuationAt T 0 r) h.first - r := by
    unfold dx
    rw [recover z hz,he]
  refine hK.eq_singleton_of_constant_valuation (fun y hy z hz => ?_)
  have unique : x y = x z := by
    refine hK.scalar_eq_of_contact (du := dx) (by unfold x; fun_prop)
      (fun w hw t ht => (jointTrajectory_deriv_coords (jointFlow_trajectory T β (hK.domain hw)).2 ht h.first).2)
      (finite.countable.dense_compl ℝ) ?_ hy hz
    intro r hr
    by_cases inRange : r ∈ Ioo 0 1
    · have hne : propensity T β (h.valuationAt T 0 r) h.first - r ≠ 0 := by
        intro e
        have eq := sub_eq_zero.mp e
        exact hr ⟨_,h.equilibrium_of_frequency_fixed T β inRange eq,eq⟩
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact Or.inl fun w hw he => (contact w hw he).trans_lt hn
      · exact Or.inr fun w hw he => hp.trans_eq (contact w hw he).symm
    · exact Or.inl fun w hw he => (inRange (he ▸ h.freq_mem_interval (hK.domain hw).2)).elim
  rw [recover y hy,recover z hz,unique]

/-- At most two active classes suffice even if a singleton or the pair
menu is absent. This includes the case of one retained class. -/
theorem IsJointChainSet.eq_singleton_of_twoClasses (hK : IsJointChainSet T β K)
    (hc : Fintype.card S ≤ 2) : ∃ v, IsSVE T β v ∧ K = {(v, propensity T β v)} := by
  by_cases h : Fintype.card S = 2
  · obtain ⟨s,t,hst,he⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset S).card = 2 from h)
    refine hK.eq_singleton_binary ⟨s,t,hst,fun i => ?_⟩
    have hi := Finset.mem_univ i
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hi
  · have one : Fintype.card S ≤ 1 := by omega
    obtain ⟨s⟩ := T.support.nonempty_class
    refine hK.eq_singleton_of_oneClass ⟨s,fun i hi => ?_⟩
    exact (hi (Finset.card_le_one.mp one i (Finset.mem_univ _) s (Finset.mem_univ _))).elim

/-- After selecting one physical representative per active class, a cover
with at most one extra alternative can have only one repeated active label.
The same exceptional label works for all sensitivities. -/
theorem ObjectiveModel.oneClass_assessment_of_supported_card {A : Type*} [Fintype A] [DecidableEq A]
    (D : ObjectiveModel A S) (B : Finset A) (small : B.card ≤ Fintype.card D.ActiveClass + 1)
    (covers : ∀ ψ, 0 < D.mass ψ → ψ.val ⊆ B) :
    ∃ j : D.ActiveClass, ∀ i ≠ j, ∃ d : ℝ, ∀ β v, assessment D.reducedTree β v i = d := by
  have represented (i : D.ActiveClass) : ∃ a ∈ B, D.classOf a = i.val := by
    obtain ⟨ψ,hp,hs⟩ := (D.mem_activeLabels _).mp i.property
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hs
    exact ⟨a,covers ψ hp ha,he⟩
  choose rep hmem hclass using represented
  have inj : Function.Injective rep := fun i j he =>
    Subtype.ext ((hclass i).symm.trans ((congrArg D.classOf he).trans (hclass j)))
  let R := Finset.univ.image rep
  have sub : R ⊆ B := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hmem i
  have spare : (B \ R).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset sub,show R.card = Fintype.card D.ActiveClass from
      (Finset.card_image_of_injective Finset.univ inj).trans Finset.card_univ]
    omega
  obtain ⟨j,hex⟩ : ∃ j : D.ActiveClass, ∀ i : D.ActiveClass, ∀ a ∈ B \ R, D.classOf a = i.val → i = j := by
    by_cases h : ∃ i : D.ActiveClass, ∃ a ∈ B \ R, D.classOf a = i.val
    · obtain ⟨j,b,hb,eb⟩ := h
      refine ⟨j,fun i a ha ea => Subtype.ext ?_⟩
      exact ea.symm.trans ((congrArg D.classOf (Finset.card_le_one.mp spare a ha b hb)).trans eb)
    · exact ⟨Classical.choice D.reducedTree.support.nonempty_class,
        fun i a ha ea => (h ⟨i,a,ha,ea⟩).elim⟩
  refine ⟨j,fun i hi => ⟨D.mean (rep i),fun β v =>
    D.assessment_of_supported_class_mean B covers (fun a ha ea => ?_) β v⟩⟩
  have hr : a ∈ R := by
    by_contra hn
    exact hi (hex i a (Finset.mem_sdiff.mpr ⟨ha,hn⟩) ea)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
  have hki : k = i := Subtype.ext ((hclass k).symm.trans ea)
  rw [hki]

end CQL
