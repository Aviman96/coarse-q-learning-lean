module

public import CQL.Core.ObjectiveReduction

/-!
# Constant competitive-menu payoffs

December 24, §3.3, equation (8), lines 643–655, physical p. 17.
Competition counts retained classes. A singleton may have several physical
alternatives, and its payoff is unconstrained.
-/

@[expose] public section

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Each class has one common payoff in the supported competitive menus
where it is present. A class that never competes may use any witness. -/
def ConstantCompetitivePayoffs (T : ReducedTree S) : Prop :=
  ∀ s : S, ∃ b : ℝ, ∀ ω : Menu T.support, s ∈ ω.val → 2 ≤ ω.val.card → payoff0 T ω.val s = b

/-- On the required incidences, the same statement uses the primitive
payoff parameters directly. -/
theorem ConstantCompetitivePayoffs.iff_incidence (T : ReducedTree S) :
    ConstantCompetitivePayoffs T ↔
      ∀ s : S, ∃ b : ℝ, ∀ (ω : Menu T.support) (hs : s ∈ ω.val),
        2 ≤ ω.val.card → T.parameters.payoff ⟨ω,⟨s,hs⟩⟩ = b := by
  constructor
  · intro h s
    obtain ⟨b,hb⟩ := h s
    exact ⟨b,fun ω hs hc => (payoff0_of_mem T ω.property hs).symm.trans (hb ω hs hc)⟩
  · intro h s
    obtain ⟨b,hb⟩ := h s
    exact ⟨b,fun ω hs hc => (payoff0_of_mem T ω.property hs).trans (hb ω hs hc)⟩

/-- The full-menu value is a witness even if no competitive menu exists. -/
theorem ConstantCompetitivePayoffs.of_competitive_univ (T : ReducedTree S)
    (h : ∀ ω : Menu T.support, 2 ≤ ω.val.card → ω.val = Finset.univ) :
    ConstantCompetitivePayoffs T :=
  fun s => ⟨payoff0 T Finset.univ s,fun ω _ hc => congrArg (fun m => payoff0 T m s) (h ω hc)⟩

/-- With at most two retained classes a competitive menu exhausts them. -/
theorem ConstantCompetitivePayoffs.of_twoClasses (T : ReducedTree S) (h : Fintype.card S ≤ 2) :
    ConstantCompetitivePayoffs T :=
  .of_competitive_univ T fun ω hc => Finset.eq_of_subset_of_card_le (Finset.subset_univ ω.val)
    (Finset.card_univ.trans_le (h.trans hc))

/-- If all supported menus are singletons every payoff array qualifies. -/
theorem ConstantCompetitivePayoffs.of_no_competitive (T : ReducedTree S)
    (h : ∀ ω : Menu T.support, ω.val.card ≤ 1) : ConstantCompetitivePayoffs T :=
  fun _ => ⟨0,fun ω _ hc => False.elim (Nat.not_succ_le_self 1 (hc.trans (h ω)))⟩

/-- The physical formulation of full competitive availability is equivalent
to the reduced one, including when several menus have the same class image. -/
theorem ObjectiveModel.competitive_univ_iff {A : Type*} [Fintype A] [DecidableEq A]
    (D : ObjectiveModel A S) :
    (∀ ω : Menu D.reducedTree.support, 2 ≤ ω.val.card → ω.val = Finset.univ) ↔
      ∀ ψ, 0 < D.mass ψ → 2 ≤ (D.classMenu ψ).card →
        ∀ s : D.ActiveClass, ∃ a ∈ ψ.val, D.classOf a = s.val := by
  constructor
  · intro h ψ hp hc s
    have hm := (D.mem_reducedSupport _).mpr ((D.fiberMass_pos_iff _).mpr ⟨ψ,rfl,hp⟩)
    have he : D.classMenu ψ = Finset.univ := h ⟨_,hm⟩ hc
    exact Finset.mem_image.mp ((D.mem_classMenu ψ s).mp (by rw [he]; exact Finset.mem_univ _))
  · intro h ω hc
    obtain ⟨ψ,he,hp⟩ := (D.fiberMass_pos_iff _).mp ((D.mem_reducedSupport _).mp ω.property)
    refine Finset.eq_univ_of_forall fun s => ?_
    rw [← he]
    exact (D.mem_classMenu ψ s).mpr (Finset.mem_image.mpr (h ψ hp (he.symm ▸ hc) s))

end CQL
