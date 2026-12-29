module

public import CQL.Equilibrium.HighSingletonThreshold

/-! December D.9. The finite family of inclusion-minimal hitting sets
of supported competitive menus is independent of all payoffs. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def Hits (H : Finset S) : Prop :=
  ∀ ω : Menu T.support, 2 ≤ ω.val.card → ∃ i ∈ ω.val, i ∈ H

def MinimalHit (H : Finset S) : Prop :=
  Hits T H ∧ ∀ K ⊆ H, Hits T K → H ⊆ K

def hittingFamily : Finset (Finset S) := by
  classical
  exact univ.filter (MinimalHit T)

@[simp] theorem mem_hittingFamily {H : Finset S} : H ∈ hittingFamily T ↔ MinimalHit T H := by
  classical
  simp [hittingFamily]

theorem hits_erase (p : S) : Hits T (univ.erase p) := by
  intro ω hω
  obtain ⟨i,j,hi,hj,ne⟩ := one_lt_card_iff.mp hω
  by_cases ip : i = p
  · subst i
    exact ⟨j,hj,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
  · exact ⟨i,hi,mem_erase.mpr ⟨ip,mem_univ _⟩⟩

theorem hits_contains_minimal {R : Finset S} (cover : Hits T R) :
    ∃ H ∈ hittingFamily T, H ⊆ R := by
  classical
  let C := R.powerset.filter (Hits T)
  have hc : R ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),cover⟩
  obtain ⟨H,hh,hmin⟩ := C.exists_min_image Finset.card ⟨R,hc⟩
  obtain ⟨sub,hit⟩ := mem_filter.mp hh
  have hr := mem_powerset.mp sub
  refine ⟨H,(mem_hittingFamily T).mpr ⟨hit,?_⟩,hr⟩
  intro K hk covers
  by_contra hn
  have lt := card_lt_card (show K ⊂ H from ⟨hk,hn⟩)
  exact lt.not_ge (hmin K (mem_filter.mpr ⟨mem_powerset.mpr (hk.trans hr),covers⟩))

/-- The witness for a member remains unassigned until that member is chosen. -/
theorem exclusive_menu {H : Finset S} (minimal : MinimalHit T H) {p : S} (hp : p ∈ H) :
    ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧ p ∈ ω.val ∧ ∀ i ∈ ω.val, i ∈ H → i = p := by
  have hn : ¬ Hits T (H.erase p) := fun cover =>
    notMem_erase p H (minimal.2 _ (erase_subset _ _) cover hp)
  unfold Hits at hn
  push Not at hn
  obtain ⟨ω,hω,miss⟩ := hn
  have single (i : S) (hi : i ∈ ω.val) (hh : i ∈ H) : i = p := by
    by_contra ne
    exact miss i hi (mem_erase.mpr ⟨ne,hh⟩)
  obtain ⟨i,hi,hh⟩ := minimal.1 ω hω
  exact ⟨ω,hω,single i hi hh ▸ hi,single⟩

theorem two_le_hittingFamily (h : Assumptions T) : 2 ≤ (hittingFamily T).card := by
  obtain ⟨s,_⟩ := classes_nonempty T
  obtain ⟨H,hh,_⟩ := hits_contains_minimal T (hits_erase T s)
  obtain ⟨ω,hω⟩ := competitiveRows_nonempty T h
  obtain ⟨p,_,hp⟩ := ((mem_hittingFamily T).mp hh).1 ω (mem_filter.mp hω).2
  obtain ⟨K,hk,sub⟩ := hits_contains_minimal T (hits_erase T p)
  exact one_lt_card_iff.mpr ⟨H,K,hh,hk,fun he => notMem_erase p univ (sub (he ▸ hp))⟩

theorem binary_minimal (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus)
    (p : S) : MinimalHit T (univ.erase p) := by
  refine ⟨hits_erase T p,?_⟩
  intro K sub cover i hi
  have ne := (mem_erase.mp hi).1
  let ω : Menu T.support := ⟨{i,p},binary _ _ ne⟩
  have hc : 2 ≤ ω.val.card := (card_pair ne).ge
  obtain ⟨j,hj,hk⟩ := cover ω hc
  rcases mem_insert.mp hj with rfl | he
  · exact hk
  · exact ((mem_erase.mp (sub hk)).1 (mem_singleton.mp he)).elim

theorem binary_hittingFamily (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus) :
    hittingFamily T = univ.image (fun p => univ.erase p) := by
  ext H
  rw [mem_hittingFamily,mem_image]
  constructor
  · intro hm
    have ne : H ≠ univ := by
      intro he
      subst H
      obtain ⟨p,hp⟩ := classes_nonempty T
      exact notMem_erase p univ (hm.2 _ (erase_subset _ _) (hits_erase T p) hp)
    obtain ⟨p,_,hp⟩ := exists_of_ssubset (ssubset_univ_iff.mpr ne)
    have sub : H ⊆ univ.erase p := by
      intro i hi
      exact mem_erase.mpr ⟨fun he => hp (he ▸ hi),mem_univ _⟩
    exact ⟨p,mem_univ _,((binary_minimal T binary p).2 _ sub hm.1).antisymm sub⟩
  · rintro ⟨p,_,rfl⟩
    exact binary_minimal T binary p

theorem binary_hitting_count (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus) :
    (hittingFamily T).card = Fintype.card S := by
  rw [binary_hittingFamily T binary,card_image_iff.mpr,card_univ]
  intro i _ j _ he
  by_contra ne
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨ne,mem_univ _⟩
  change univ.erase i = univ.erase j at he
  exact notMem_erase i univ (he.symm ▸ hi)

end CQL.HighSingleton
