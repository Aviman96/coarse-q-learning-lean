module

public import CQL.Welfare.RankingOracle
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-!
# Number of valuations in two evaluation schemes

One coordinate per incidence versus one for each strict class ranking.
The count concerns the specified implementations.
-/

@[expose] public section
noncomputable section

namespace CQL.MenuScores
variable {S : Type*} [Fintype S] [DecidableEq S] (H : MenuSupport S)

theorem coordinates : Fintype.card (Incidence H) = ∑ w : Menu H, w.val.card := by
  simp [Incidence,Fintype.card_sigma]

theorem by_class : (∑ w : Menu H, w.val.card) = ∑ s : S, (menusFor H s).card := by
  calc
    _ = ∑ w : Menu H, ∑ s : S, if s ∈ w.val then 1 else 0 := by
      exact Finset.sum_congr rfl fun w _ => by simp
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by simp [menusFor]

def others (s : S) (w : Menu H) : Finset S := w.val.erase s

theorem others_card (s : S) :
    ((menusFor H s).image (others H s)).card = (menusFor H s).card := by
  apply Finset.card_image_of_injOn
  intro u hu v hv e
  apply Subtype.ext
  exact (Finset.insert_erase (mem_menusFor.mp hu)).symm.trans
    ((congrArg (insert s) e).trans (Finset.insert_erase (mem_menusFor.mp hv)))

theorem others_subset (s : S) :
    (menusFor H s).image (others H s) ⊆ (Finset.univ.erase s).powerset := by
  intro t ht
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_powerset.mpr (Finset.erase_subset_erase s (Finset.subset_univ _))

theorem storage :
    (∑ w : Menu H, w.val.card) ≤ Fintype.card S * 2 ^ (Fintype.card S - 1) := by
  rw [by_class]
  calc
    _ ≤ ∑ _s : S, 2 ^ (Fintype.card S - 1) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← others_card]
      simpa only [Finset.card_powerset,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] using Finset.card_le_card (others_subset H s)
    _ = _ := by simp

theorem full_storage (hall : ∀ w : Finset S, w.Nonempty → w ∈ H.menus) :
    (∑ w : Menu H, w.val.card) = Fintype.card S * 2 ^ (Fintype.card S - 1) := by
  have he (s : S) : (menusFor H s).image (others H s) = (Finset.univ.erase s).powerset := by
    refine Finset.Subset.antisymm (others_subset H s) ?_
    intro t ht
    have hn : s ∉ t := fun hs =>
      Finset.notMem_erase s _ (Finset.mem_powerset.mp ht hs)
    let w : Menu H := ⟨insert s t,hall _ ⟨s,Finset.mem_insert_self _ _⟩⟩
    exact Finset.mem_image.mpr ⟨w,mem_menusFor.mpr (Finset.mem_insert_self _ _),
      Finset.erase_insert hn⟩
  have hc (s : S) : (menusFor H s).card = 2 ^ (Fintype.card S - 1) := by
    rw [← others_card,he,Finset.card_powerset,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [by_class]
  simp [hc]

theorem ranking_count (S : Type*) [Fintype S] [DecidableEq S] :
    Fintype.card (ClassRanking S) = Nat.factorial (Fintype.card S) :=
  Fintype.card_equiv (Fintype.equivFin S)

theorem comparison (n : ℕ) (hn : 5 ≤ n) : n * 2 ^ (n-1) < Nat.factorial n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ,Nat.add_sub_cancel]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos k)
    refine lt_of_le_of_lt ?_ ih
    calc
      2 ^ k = 2 * 2 ^ (k-1) := by
        rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ k * 2 ^ (k-1) := Nat.mul_le_mul_right _ (by omega)

end CQL.MenuScores
