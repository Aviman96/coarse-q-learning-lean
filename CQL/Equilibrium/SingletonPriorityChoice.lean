module

public import CQL.Equilibrium.SingletonPriority

/-! The two pivot comparisons of Appendix D.9. Only the unrestricted
construction uses generic residual ties and distinct singleton payoffs. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def ResidualSeparated : Prop :=
  Function.Injective (anchor T) ∧ ∀ (R : Finset S) (i j : S), i ∈ R → j ∈ R → i ≠ j →
    mass0 T {i} < remainingMass T R i → mass0 T {j} < remainingMass T R j →
      remainingShare T R i ≠ remainingShare T R j

theorem share_le_one (single : ∀ i : S, {i} ∈ T.support.menus) {R : Finset S} {i : S} (hi : i ∈ R) :
    remainingShare T R i ≤ 1 := (div_le_one (remaining_positive T single hi)).mpr (singleton_le_remaining T single hi)

theorem share_lt_one (single : ∀ i : S, {i} ∈ T.support.menus) {R : Finset S} {i : S} (hi : i ∈ R) :
    remainingShare T R i < 1 ↔ mass0 T {i} < remainingMass T R i := div_lt_one (remaining_positive T single hi)

theorem generic_pivot (single : ∀ i : S, {i} ∈ T.support.menus) (sep : ResidualSeparated T)
    (R : Finset S) (hR : R.Nonempty) : ∃ p, PriorityPivot T R (fun _ => False) p := by
  by_cases competitive : ∃ k ∈ R, remainingShare T R k < 1
  · obtain ⟨k,hk,hklt⟩ := competitive
    obtain ⟨p,hp,minimum⟩ := R.exists_min_image (remainingShare T R) hR
    have low := (minimum k hk).trans_lt hklt
    refine ⟨p,hp,False.elim,?_⟩
    intro i hi d lower upper _
    obtain ⟨ip,inR⟩ := mem_erase.mp hi
    have positive := (mass0_pos_iff T _).2 (single i)
    have nonzero := positive.trans_le lower
    have dBound := upper.trans (remaining_mono T (erase_subset _ _) i)
    have hlt : remainingShare T R p < remainingShare T R i := by
      apply lt_of_le_of_ne (minimum i inR)
      intro he
      exact sep.2 R p i hp inR ip.symm ((share_lt_one T single hp).mp low)
        ((share_lt_one T single inR).mp (he ▸ low)) he
    exact Or.inl (hlt.trans_le (div_le_div_of_nonneg_left positive.le nonzero dBound))
  · have eq (i : S) (hi : i ∈ R) : remainingMass T R i = mass0 T {i} := by
      refine le_antisymm (le_of_not_gt fun h => competitive ⟨i,hi,(share_lt_one T single hi).2 h⟩)
        (singleton_le_remaining T single hi)
    obtain ⟨p,hp,maximum⟩ := R.exists_max_image (anchor T) hR
    refine ⟨p,hp,False.elim,?_⟩
    intro i hi d lower upper _
    obtain ⟨ip,inR⟩ := mem_erase.mp hi
    have le := upper.trans ((remaining_mono T (erase_subset _ _) i).trans_eq (eq i inR))
    exact Or.inr ⟨eq p hp,le_antisymm le lower,lt_of_le_of_ne (maximum i inR) (fun he => ip (sep.1 he))⟩

theorem binary_pivot (single : ∀ i : S, {i} ∈ T.support.menus)
    (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus) (b : S)
    (R : Finset S) (hR : R.Nonempty) : ∃ p, PriorityPivot T R (fun i => i=b) p := by
  rcases (R.erase b).eq_empty_or_nonempty with empty | nonempty
  · obtain ⟨p,hp⟩ := hR
    have only (i : S) (hi : i ∈ R) : i=b := by
      by_contra diff
      have he := mem_erase.mpr ⟨diff,hi⟩
      rw [empty] at he
      exact notMem_empty _ he
    have eq := only p hp
    subst p
    refine ⟨b,hp,fun _ => only,?_⟩
    intro i hi
    rw [empty] at hi
    exact (notMem_empty _ hi).elim
  · obtain ⟨p,hp,minimum⟩ := (R.erase b).exists_min_image (remainingShare T R) nonempty
    obtain ⟨pb,inR⟩ := mem_erase.mp hp
    refine ⟨p,inR,fun he => (pb he).elim,?_⟩
    intro i hi d lower upper reserve
    obtain ⟨ip,hiR⟩ := mem_erase.mp hi
    have positive := (mass0_pos_iff T _).2 (single i)
    have dpos := positive.trans_le lower
    by_cases ib : i=b
    · have hpb := (remaining_erase_lt T hiR inR (binary i p ip))
      have plow := (singleton_le_remaining T single (mem_erase.mpr ⟨ip.symm,inR⟩)).trans_lt hpb
      rw [reserve ib,div_self positive.ne']
      exact Or.inl ((share_lt_one T single inR).2 plow)
    · have strict := upper.trans_lt (remaining_erase_lt T inR hiR (binary p i ip.symm))
      exact Or.inl ((minimum i (mem_erase.mpr ⟨ib,hiR⟩)).trans_lt (div_lt_div_of_pos_left positive dpos strict))

end CQL.HighSingleton
