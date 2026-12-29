module

public import CQL.Folds.Vanishing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Restoring two deleted scales on a smooth patch

Both denominators use only the completely cleared face. They can be
evaluated after the two recovered coordinates have been erased.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function Set Filter
variable {W ι : Type*} [DecidableEq ι] (D : Rows W ι → ℝ)
    (s : Finset ι) (i j : ι)

def slope (x : Rows W ι) : ℝ := D (write (wipe s x) i 1) - D (wipe s x)

def ratio (x : Rows W ι) : ℝ := -D (wipe s x) / slope D s i x

def patch : Set (Rows W ι) := {x | slope D s i x ≠ 0 ∧ slope D s j x ≠ 0}

def restore (x : Rows W ι) : Rows W ι :=
  write (write x i (ratio D s i x)) j (ratio D s j x)

variable {D s i j} {x : Rows W ι}

theorem wipe_zero (hi : i ∈ s) (x : Rows W ι) : write (wipe s x) i 0 = wipe s x := by
  have he : (wipe s x).2 i = 0 := by simp [wipe,hi]
  simpa only [he] using write_self (wipe s x) i

theorem Face.solve (h : Face D s x) (ha : Separate D) (hi : i ∈ s) :
    slope D s i x ≠ 0 ∧ ratio D s i x = x.2 i := by
  have he := h.erase i hi
  rw [wipe_erase,ha (wipe s x) i,wipe_zero hi] at he
  change D (wipe s x) + slope D s i x * x.2 i = 0 at he
  have hn : slope D s i x ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at he
    exact h.active he
  refine ⟨hn,(div_eq_iff hn).mpr ?_⟩
  rw [mul_comm]
  linarith only [he]

theorem Face.restore (h : Face D s x) (ha : Separate D) (hi : i ∈ s) (hj : j ∈ s) :
    x ∈ patch D s i j ∧ CQL.Folds.restore D s i j x = x := by
  obtain ⟨hi',he⟩ := h.solve ha hi
  obtain ⟨hj',hf⟩ := h.solve ha hj
  exact ⟨⟨hi',hj'⟩,by rw [CQL.Folds.restore,he,hf,write_self,write_self]⟩

theorem slope_write {k : ι} (hk : k ∈ s) (t : ℝ) :
    slope D s i (write x k t) = slope D s i x := by simp only [slope,wipe_write hk]

theorem patch_write (hi : i ∈ s) (t : ℝ) :
    write x i t ∈ patch D s i j ↔ x ∈ patch D s i j := by
  simp only [patch,mem_ofPred_eq,slope_write hi]

theorem restore_write_left (hi : i ∈ s) (t : ℝ) :
    restore D s i j (write x i t) = restore D s i j x := by
  simp only [restore,ratio,slope_write hi,wipe_write hi]
  simp [write]

theorem restore_write_right (hj : j ∈ s) (t : ℝ) :
    restore D s i j (write x j t) = restore D s i j x := by
  simp only [restore,ratio,slope_write hj,wipe_write hj]
  apply Prod.ext
  · rfl
  funext k
  by_cases hk : k = j
  · subst k
    simp [write]
  simp only [write,update_of_ne hk]
  by_cases hu : k = i <;> simp [hk,hu]

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

theorem wipe_smooth (s : Finset ι) : ContDiff ℝ 1 (wipe (W := W) s) := by
  refine contDiff_fst.prodMk (contDiff_pi.mpr fun k => ?_)
  by_cases h : k ∈ s
  · simp only [h,ite_true]
    exact contDiff_const
  simp only [h,ite_false]
  exact (contDiff_apply ℝ (fun _ : ι => ℝ) k).comp contDiff_snd

theorem write_smooth {U : Set (Rows W ι)} (i : ι) {f : Rows W ι → Rows W ι}
    {g : Rows W ι → ℝ} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) :
    ContDiffOn ℝ 1 (fun x => write (f x) i (g x)) U := by
  refine hf.fst.prodMk (contDiffOn_pi.mpr fun k => ?_)
  change ContDiffOn ℝ 1 (fun x => update (f x).2 i (g x) k) U
  by_cases h : k = i
  · subst k
    simpa only [update_self] using hg
  simp only [update_of_ne h]
  exact contDiffOn_pi.mp hf.snd k

theorem slope_smooth (hd : ContDiff ℝ 1 D) (s : Finset ι) (i : ι) :
    ContDiff ℝ 1 (slope D s i) := by
  have hw : ContDiff ℝ 1 (fun x : Rows W ι => write (wipe s x) i 1) :=
    contDiffOn_univ.mp (write_smooth i (wipe_smooth s).contDiffOn contDiffOn_const)
  exact (hd.comp hw).sub (hd.comp (wipe_smooth s))

theorem patch_open (hd : ContDiff ℝ 1 D) (s : Finset ι) (i j : ι) :
    IsOpen (patch D s i j) :=
  (isOpen_ne_fun (slope_smooth hd s i).continuous continuous_const).inter
    (isOpen_ne_fun (slope_smooth hd s j).continuous continuous_const)

theorem restore_smooth (hd : ContDiff ℝ 1 D) (s : Finset ι) (i j : ι) :
    ContDiffOn ℝ 1 (restore D s i j) (patch D s i j) := by
  have hr := (hd.comp (wipe_smooth s)).neg.contDiffOn (s := patch D s i j)
  exact write_smooth j (write_smooth i contDiffOn_id
    (hr.div (slope_smooth hd s i).contDiffOn (fun _ h => h.1)))
    (hr.div (slope_smooth hd s j).contDiffOn (fun _ h => h.2))

end CQL.Folds
