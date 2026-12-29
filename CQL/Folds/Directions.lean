module

public import CQL.Folds.Reconstruction

/-!
# A deleted direction on a coordinate hyperplane

After restoration the map still takes the required values on the
patch. Its derivative, even paired with the hyperplane coordinate, has
the second deleted axis in its kernel.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function Set Filter
variable {W ι F : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Rows W ι → ℝ} {x : Rows W ι} {s : Finset ι} {i j : ι}

def coord (i : ι) (x : Rows W ι) := x.2 i

omit [DecidableEq ι] in
theorem coord_smooth (i : ι) : ContDiff ℝ 1 (coord (W := W) i) :=
  (contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_snd

theorem coord_submersion (i : ι) (x : Rows W ι) : fderiv ℝ (coord i) x ≠ 0 := by
  intro hn
  have hv : HasDerivAt (fun t : ℝ => x + t • axis W i) (axis W i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis W i)).const_add x
  have hh : HasFDerivAt (coord i) (0 : Rows W ι →L[ℝ] ℝ) (x + (0:ℝ) • axis W i) := by
    simpa [hn] using ((coord_smooth (W := W) i).differentiable one_ne_zero x).hasFDerivAt
  have hu : HasDerivAt (fun t : ℝ => coord i (x + t • axis W i)) 0 0 :=
    by simpa [Function.comp_def] using hh.comp_hasDerivAt (0 : ℝ) hv
  have he : HasDerivAt (fun t : ℝ => coord i (x + t • axis W i)) 1 0 := by
    simp only [slide,coord,write,update_self]
    exact (hasDerivAt_id' (0 : ℝ)).const_add (x.2 i)
  exact one_ne_zero (he.unique hu)

theorem erased_kernel {G : Rows W ι → F} (hd : DifferentiableAt ℝ G x)
    (j : ι) (he : ∀ t, G (write x j t) = G x) :
    ¬ Injective (fderiv ℝ G x) := by
  have hv : HasDerivAt (fun t : ℝ => x + t • axis W j) (axis W j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis W j)).const_add x
  have hh : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • axis W j) := by
    simpa using hd.hasFDerivAt
  have hu : HasDerivAt (fun t : ℝ => G (x + t • axis W j)) (fderiv ℝ G x (axis W j)) 0 :=
    hh.comp_hasDerivAt (0 : ℝ) hv
  have hf : (fun t : ℝ => G (x + t • axis W j)) = fun _ => G x := by
    funext t
    rw [slide,he]
  rw [hf] at hu
  intro hi
  exact axis_ne j (hi ((hu.unique (hasDerivAt_const _ _)).trans (map_zero _).symm))

theorem restored_singular {L : Rows W ι → F} (hx : x ∈ patch D s i j)
    (hd : ContDiff ℝ 1 D) (hl : ContDiff ℝ 1 L) (hj : j ∈ s) (hne : j ≠ i) :
    ¬ Injective (fderiv ℝ (fun y => (L (restore D s i j y),coord i y)) x) := by
  have hr := ((restore_smooth hd s i j).contDiffAt ((patch_open hd s i j).mem_nhds hx))
  refine erased_kernel (((hl.differentiable one_ne_zero _).comp x (hr.differentiableAt one_ne_zero)).prodMk
    ((coord_smooth i).differentiable one_ne_zero _)) j ?_
  intro t
  rw [restore_write_right hj]
  simp [coord,write,hne.symm]

end CQL.Folds
