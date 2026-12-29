module

public import CQL.Folds.Scaling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Minimal nonzero face at a separately affine critical zero
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function Set Filter
variable {W ι : Type*} [DecidableEq ι]

def wipe (s : Finset ι) (x : Rows W ι) : Rows W ι :=
  (x.1,fun i => if i ∈ s then 0 else x.2 i)

theorem wipe_empty (x : Rows W ι) : wipe ∅ x = x := by simp [wipe]

theorem wipe_all [Fintype ι] (x : Rows W ι) : wipe Finset.univ x = (x.1,0) := by
  apply Prod.ext
  · rfl
  funext i
  simp [wipe]

theorem wipe_singleton (i : ι) (x : Rows W ι) : wipe {i} x = write x i 0 := by
  apply Prod.ext
  · rfl
  funext j
  by_cases h : j = i <;> simp [wipe,write,h]

theorem wipe_erase (s : Finset ι) (i : ι) (x : Rows W ι) :
    wipe (s.erase i) x = write (wipe s x) i (x.2 i) := by
  apply Prod.ext
  · rfl
  funext j
  by_cases h : j = i <;> simp [wipe,write,h]

theorem wipe_write {s : Finset ι} {i : ι} (hi : i ∈ s) (x : Rows W ι) (t : ℝ) :
    wipe s (write x i t) = wipe s x := by
  apply Prod.ext
  · rfl
  funext j
  by_cases h : j = i <;> simp [wipe,write,h,hi]

structure Face (D : Rows W ι → ℝ) (s : Finset ι) (x : Rows W ι) : Prop where
  active : D (wipe s x) ≠ 0
  erase : ∀ i ∈ s, D (wipe (s.erase i) x) = 0

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

theorem Separate.minimal {D : Rows W ι → ℝ} (h : Separate D) {x : Rows W ι}
    (hd : DifferentiableAt ℝ D x) (h0 : D (x.1,0) ≠ 0)
    (hz : D x = 0) (hc : fderiv ℝ D x = 0) :
    ∃ s : Finset ι, Face D s x ∧ ∃ i ∈ s, ∃ j ∈ s, j ≠ i := by
  let S := Finset.univ.filter (fun s : Finset ι => D (wipe s x) ≠ 0)
  have he : S.Nonempty := ⟨Finset.univ,by simp [S,wipe_all,h0]⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image S Finset.card he
  have ha := (Finset.mem_filter.mp hs).2
  refine ⟨s,⟨ha,?_⟩,?_⟩
  · intro i hi
    by_contra hn
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  · have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact ha ((congrArg D (wipe_empty x)).trans hz))
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,hi,?_⟩
    by_contra! hh
    have hu : s = {i} := by
      ext j
      rw [Finset.mem_singleton]
      exact ⟨hh j,fun hji => hji.symm ▸ hi⟩
    exact ha (by rw [hu,wipe_singleton,h.critical hd hc,hz])

end CQL.Folds
