module

public import CQL.Math.JacobianRows
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Moving the derivative off a compactly supported row

Only one output coordinate needs to be compactly supported. The other
rows may grow at infinity. Each product entering integration by parts
has a compactly supported factor.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Equiv MeasureTheory
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : Rows ι} {i : ι}

theorem Smooth.integrable_term (h : Smooth u) (hc : HasCompactSupport (u i))
    (σ : Perm ι) : Integrable (term u σ) := by
  rw [show term u σ = minorTerm u i σ * part (u i) (σ i) from funext (term_eq u σ i)]
  exact ((h.minor i σ).continuous.mul (smooth_part (h i) (σ i)).continuous
    ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (axis (σ i))).mul_left

theorem Smooth.integrable_flux (h : Smooth u) (hc : HasCompactSupport (u i)) (σ : Perm ι) :
    Integrable (fun x => (∑ j ∈ Finset.univ.erase i, mixed u i j σ x) * u i x) := by
  simp only [← h.minor_part i σ]
  exact ((smooth_part (h.minor i σ) (σ i)).continuous.mul (h i).continuous
    ).integrable_of_hasCompactSupport hc.mul_left

theorem Smooth.flux (h : Smooth u) (hc : HasCompactSupport (u i)) (σ : Perm ι) :
    (∫ x, term u σ x) =
      -∫ x, (∑ j ∈ Finset.univ.erase i, mixed u i j σ x) * u i x := by
  have hm := h.minor i σ
  have hl := h.integrable_flux hc σ
  simp only [← h.minor_part i σ] at hl
  have hr : Integrable (fun x => minorTerm u i σ x * part (u i) (σ i) x) := by
    rw [← show term u σ = (fun x => minorTerm u i σ x * part (u i) (σ i) x) from
      funext (term_eq u σ i)]
    exact h.integrable_term hc σ
  have hb : Integrable (fun x => minorTerm u i σ x * u i x) :=
    (hm.continuous.mul (h i).continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [term_eq u σ i, ← h.minor_part i σ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis (σ i))
    (f := minorTerm u i σ) (g := u i) hl hr hb
    (fun x _ => hm.differentiable (by simp) x)
    (fun x _ => (h i).differentiable (by simp) x)

end CQL.Orientation
