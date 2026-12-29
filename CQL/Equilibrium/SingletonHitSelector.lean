module

public import CQL.Equilibrium.SingletonHittingAssignment

/-! December D.9. Only actually supported contests enter the share bound.
The output selector is chosen before any shift or baseline payoff variation. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def competitiveWinners (a : Selector T.support) : Finset S :=
  (competitiveRows T).image (fun ω => (a ω).val)

theorem mem_competitiveWinners {a : Selector T.support} {i : S} :
    i ∈ competitiveWinners T a ↔ ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧ (a ω).val = i := by
  simp [competitiveWinners,competitiveRows]

structure HitSelector (h : Assumptions T) (H : Finset S) (a : Selector T.support) : Prop where
  winners : competitiveWinners T a = H
  insider : ∀ i ∈ H, mass0 T {i} + leastCompetitiveMass T h ≤ selectionMass T (pureProfile a) i
  outsider : ∀ i ∉ H, singletonShare T (pureProfile a) i = 1
  within : ∀ (ω : Menu T.support) (j : S), j ∈ ω.val → j ≠ (a ω).val →
    hittingGap T h ≤ singletonShare T (pureProfile a) j - singletonShare T (pureProfile a) (a ω).val
  across : ∀ i ∈ H, ∀ j ∉ H, hittingGap T h ≤
    singletonShare T (pureProfile a) j - singletonShare T (pureProfile a) i

theorem hit_selector_exists (h : Assumptions T) {H : Finset S} (minimal : MinimalHit T H) :
    ∃ a : Selector T.support, HitSelector T h H a := by
  obtain ⟨f,hf⟩ := hitting_assignment T h minimal univ (fun _ _ => mem_univ _)
  let a := scoreSelector T.support f
  let q := pureProfile a
  have inj : Function.Injective f := fun _ _ he => hf.inj (mem_univ _) (mem_univ _) he
  have mass (i : S) : selectionMass T q i = wonMass T univ f i := physical_win_mass T f inj i
  have comp (ω : Menu T.support) (hc : 2 ≤ ω.val.card) :=
    hf.comparison ω hc (subset_univ _) _ (a ω).property (scoreSelector_max _ _ _)
  have upper (i : S) : selectionMass T q i ≤ 1 :=
    (selectionMass_le_availability T q i).trans (availability_le_one T i)
  have inside (i : S) (hi : i ∈ H) : mass0 T {i} + leastCompetitiveMass T h ≤ selectionMass T q i :=
    (hf.inside i (mem_univ _) hi).trans_eq (mass i).symm
  have outside (i : S) (hi : i ∉ H) : singletonShare T q i = 1 := by
    rw [singletonShare,mass,hf.outside i (mem_univ _) hi,div_self ((mass0_pos_iff T _).mpr (h.singleton i)).ne']
  have across (i : S) (hi : i ∈ H) (j : S) (hj : j ∉ H) :
      hittingGap T h ≤ singletonShare T q j - singletonShare T q i := by
    rw [outside j hj]
    exact insider_gap T h (inside i hi) (upper i)
  refine ⟨a,?_,inside,outside,?_,across⟩
  · ext i
    rw [mem_competitiveWinners]
    constructor
    · rintro ⟨ω,hc,rfl⟩
      exact (comp ω hc).1
    · intro hi
      obtain ⟨ω,hc,_,only⟩ := exclusive_menu T minimal hi
      exact ⟨ω,hc,only _ (a ω).property (comp ω hc).1⟩
  · intro ω j hj ne
    have hc : 2 ≤ ω.val.card := one_lt_card_iff.mpr ⟨j,_,hj,(a ω).property,ne⟩
    by_cases jh : j ∈ H
    · change hittingGap T h ≤ singletonShare T q j - singletonShare T q (a ω).val
      rw [singletonShare,singletonShare,mass,mass]
      exact (comp ω hc).2 j hj jh ne
    · exact across _ (comp ω hc).1 j jh

/-- Distinct members of the family already differ in a supported competitive contest. -/
theorem hit_selectors_distinct (h : Assumptions T) {H K : Finset S} {a b : Selector T.support}
    (ha : HitSelector T h H a) (hb : HitSelector T h K b) (ne : H ≠ K) :
    ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧ (a ω).val ≠ (b ω).val := by
  by_contra hn
  push Not at hn
  apply ne
  rw [← ha.winners,← hb.winners]
  exact image_congr (fun ω hω => hn ω (mem_filter.mp hω).2)

end CQL.HighSingleton
