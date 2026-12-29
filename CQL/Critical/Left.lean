module

public import CQL.Folds.Augmented

/-!
# Response of a singular state derivative

A nonzero reset cofactor forces the coordinate vector to be
outside the image of the singular state derivative. Otherwise
that image would also contain the entire image of the invertible
reset derivative.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {ι : Type*} [Fintype ι] {g : Assessment ι} {x : Plane ι} {c l : ι → ℝ}

theorem onto_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) : Surjective A ↔ LinearMap.det A ≠ 0 := by
  rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective]

def stateLinear (g : Assessment ι) (c l : ι → ℝ) (x : Plane ι) :=
  (fderiv ℝ (residual g c l) x).toLinearMap.comp (LinearMap.inl ℝ (ι → ℝ) ℝ)

theorem residual_derivative (hg : DifferentiableAt ℝ g x) (c l : ι → ℝ) (u : Plane ι) :
    fderiv ℝ (residual g c l) x u = u.1 - l * fderiv ℝ g x u := by
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub
    ((hg.hasFDerivAt.const_mul l).add_const c)
  change HasFDerivAt (residual g c l) _ x at hh
  rw [hh.fderiv]
  rfl

theorem stateLinear_apply (hg : DifferentiableAt ℝ g x) (c l u : ι → ℝ) :
    stateLinear g c l x u = u - l * fderiv ℝ g x (u,0) :=
  residual_derivative hg c l (u,0)

variable [DecidableEq ι] {i : ι}

theorem shift_outside (hg : DifferentiableAt ℝ g x)
    (hd : stateDet (residual g c l) x = 0)
    (hr : rowsDet (stateMatrix g) (write (x,l) i 0) ≠ 0) (u : ι → ℝ) :
    stateLinear g c l x u ≠ Pi.single i 1 := by
  intro hu
  have hn : Surjective (stateLinear g c (update l i 0) x) := by
    rw [onto_iff]
    change stateDet (residual g c (update l i 0)) x ≠ 0
    rw [residual_det x hg]
    exact hr
  have hh : Surjective (stateLinear g c l x) := by
    intro w
    obtain ⟨v,rfl⟩ := hn w
    refine ⟨v + (l i * fderiv ℝ g x (v,0) i) • u,?_⟩
    rw [map_add,map_smul,hu,stateLinear_apply hg,stateLinear_apply hg]
    ext k
    by_cases h : k = i
    · subst k
      simp
    simp [h]
  exact (onto_iff _).mp hh hd

end CQL.Critical
