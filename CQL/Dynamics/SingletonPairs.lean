module

public import CQL.Dynamics.SingletonHitBranches

/-! December main text at line 929. Disjoint pairs and the grand
menu give a binary choice in each pair, with no double counting when
there is just one pair. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset Filter
variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (T : ReducedTree S) (e : I × Bool ≃ S)

def pairPick (σ : I → Bool) : Finset S := univ.image (fun i => e (i,σ i))

omit [Fintype S] in
@[simp] theorem mem_pairPick (σ : I → Bool) (i : I) (b : Bool) :
    e (i,b) ∈ pairPick e σ ↔ σ i = b := by
  simp [pairPick]

omit [Fintype S] in
theorem pairPick_injective : Function.Injective (pairPick e) := by
  intro σ τ eq
  funext i
  apply (mem_pairPick e σ i (τ i)).mp
  rw [eq,mem_pairPick]

structure PairedSupport : Prop where
  pairs : ∀ i, {e (i,false),e (i,true)} ∈ T.support.menus
  grand : (univ : Finset S) ∈ T.support.menus
  only : ∀ ω : Menu T.support, 2 ≤ ω.val.card →
    ω.val = univ ∨ ∃ i, ω.val = {e (i,false),e (i,true)}

omit [Fintype I] in
theorem hits_choose (paired : PairedSupport T e) {H : Finset S} (hits : Hits T H) (i : I) :
    ∃ b : Bool, e (i,b) ∈ H := by
  let ω : Menu T.support := ⟨{e (i,false),e (i,true)},paired.pairs i⟩
  have ne : e (i,false) ≠ e (i,true) := e.injective.ne (by simp)
  have hc : 2 ≤ ω.val.card := (card_pair ne).ge
  obtain ⟨s,hs,hh⟩ := hits ω hc
  rcases mem_insert.mp hs with rfl | hs
  · exact ⟨false,hh⟩
  · exact ⟨true,mem_singleton.mp hs ▸ hh⟩

theorem pairPick_hits (paired : PairedSupport T e) (σ : I → Bool) : Hits T (pairPick e σ) := by
  intro ω hω
  rcases paired.only ω hω with hg | ⟨i,hi⟩
  · obtain ⟨s⟩ := T.support.nonempty_class
    let i := (e.symm s).1
    exact ⟨e (i,σ i),by rw [hg]; exact mem_univ _,(mem_pairPick e σ i _).mpr rfl⟩
  · refine ⟨e (i,σ i),?_,(mem_pairPick e σ i _).mpr rfl⟩
    rw [hi]
    cases σ i <;> simp

theorem pairPick_minimal (paired : PairedSupport T e) (σ : I → Bool) :
    MinimalHit T (pairPick e σ) := by
  refine ⟨pairPick_hits T e paired σ,?_⟩
  intro K sub hits s hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb⟩ := hits_choose T e paired hits i
  rwa [(mem_pairPick e σ i b).mp (sub hb)]

open Classical in
theorem paired_hitting_family (paired : PairedSupport T e) :
    hittingFamily T = univ.image (pairPick e) := by
  classical
  ext H
  rw [mem_hittingFamily,mem_image]
  constructor
  · intro hm
    choose σ hσ using hits_choose T e paired hm.1
    have sub : pairPick e σ ⊆ H := by
      intro s hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact hσ i
    exact ⟨σ,mem_univ _,sub.antisymm (hm.2 _ sub (pairPick_hits T e paired σ))⟩
  · rintro ⟨σ,_,rfl⟩
    exact pairPick_minimal T e paired σ

theorem paired_hitting_count (paired : PairedSupport T e) :
    Fintype.card S = 2 * Fintype.card I ∧ (hittingFamily T).card = 2 ^ Fintype.card I := by
  classical
  constructor
  · rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
  · rw [paired_hitting_family T e paired,card_image_of_injective _ (pairPick_injective e),
      card_univ,Fintype.card_fun,Fintype.card_bool]

theorem paired_stable_count (paired : PairedSupport T e) (h : Assumptions T)
    {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    ∀ᶠ β in atTop, ∃ E : Finset (Valuation S), E.card = 2 ^ Fintype.card I ∧
      ∀ v ∈ E, StableAt (shift T z) β v := by
  rw [← (paired_hitting_count T e paired).2]
  exact stable_count T h hz

end CQL.HighSingleton
