module

public import CQL.Critical.Discard
public import CQL.Critical.Discriminant

/-!
# Generic propagation between two rows

The exceptional set lies in the projection of an analytic zero set
after eliminating one row. The same exceptional set works for every
singular point above a parameter, including a nonisolated fiber.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {W ι F : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {D q : Rows W ι → ℝ} {L : Rows W ι → F} {i j : ι}

omit [FiniteDimensional ℝ W] in
theorem minor_ignores (h : i ≠ j) : Ignores (minor D i j) (axis W i) := by
  intro x t
  simp only [slide,minor,sample_write h]

theorem switch_ae (μ : Measure F) [μ.IsAddHaarMeasure]
    (hd : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (hs : Separate D) (hc : ∀ x, AnalyticAt ℝ D x) (hl : ContDiff ℝ 1 L) :
    ∀ᵐ y ∂μ, ∀ i j, i ≠ j → (∃ a, minor D i j a ≠ 0) →
      ∀ x, L x = y → D x = 0 → x.2 j ≠ 0 →
        D (write x i 0) ≠ 0 → D (write x j 0) ≠ 0 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i ≠ j ∧ ∃ a, minor D i j a ≠ 0
  · have hcont : ContDiff ℝ 1 D :=
      contDiff_iff_contDiffAt.mpr fun x => (hc x).contDiffAt
    have hz := discarded μ hd hs hcont hl (analytic_minor hc i j) h.2 (minor_ignores (D := D) h.1)
    rw [ae_iff]
    refine measure_mono_null ?_ hz
    intro y hy
    by_contra hn
    apply hy
    intro _ _ x hx he hne hi hj
    exact hn ⟨x,⟨he,hi,minor_vanishes hs he hj hne i⟩,hx⟩
  exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim

theorem pivot_ae (μ : Measure F) [μ.IsAddHaarMeasure]
    (hf : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (ha : Separate D) (h0 : ∀ w, D (w,0) ≠ 0)
    (hc : ∀ x, AnalyticAt ℝ D x) (hl : ContDiff ℝ 1 L) :
    ∀ᵐ y ∂μ, ∀ x, L x = y → D x = 0 → ∃ i, D (write x i 0) ≠ 0 := by
  have hd : ContDiff ℝ 1 D :=
    contDiff_iff_contDiffAt.mpr fun x => (hc x).contDiffAt
  have hz := vanishing_resets μ hf ha h0 hd hl
  rw [ae_iff]
  refine measure_mono_null ?_ hz
  intro y hy
  by_contra hn
  apply hy
  intro x hx he
  by_contra! h
  exact hn ⟨x,⟨he,h⟩,hx⟩

end CQL.Critical
