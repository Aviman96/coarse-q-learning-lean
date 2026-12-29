module

public import CQL.Probability.ObjectiveSampling
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Appendix A, lines 313–315, physical PDF p. 50. Finite stationary primitive
laws give one tail cutoff across both alternative and date. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {M₂ : ℝ}

theorem RewardMoments.primitiveSquareTails (hm : RewardMoments D R M₂) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a : A,
      (∫ r in {r : ℝ | K < r ^ 2}, r ^ 2 ∂R.law a) < ε := by
  intro ε hε
  let U (n : ℕ) := {r : ℝ | (n:ℝ) < r^2}
  have hu (n : ℕ) : MeasurableSet (U n) := measurableSet_lt measurable_const (measurable_id.pow_const 2)
  let Z (n : ℕ) := (U n).indicator (fun r : ℝ => r^2)
  have hl (a : A) : Tendsto (fun n => ∫ r, Z n r ∂R.law a) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ => (0:ℝ))
      (fun r : ℝ => r^2) (fun n => ((measurable_id.pow_const 2).indicator (hu n)).aestronglyMeasurable)
      (hm.squareIntegrable a) (fun n => ae_of_all _ fun r => by
        by_cases h : r ∈ U n <;> simp [h, Real.norm_eq_abs, sq_nonneg])
      (ae_of_all _ fun r => tendsto_const_nhds.congr' (by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r^2 : ℝ)] with n hn
        simp [U, not_lt.mpr hn]))
    simpa [Z] using hh
  have hall : ∀ᶠ n : ℕ in atTop, ∀ a : A, (∫ r, Z n r ∂R.law a) < ε :=
    eventually_all.mpr fun a => (hl a).eventually_lt_const hε
  obtain ⟨n, hn, ha⟩ := (eventually_gt_atTop 0 |>.and hall).exists
  exact ⟨n, Nat.cast_pos.mpr hn, fun a => by simpa [Z, U, integral_indicator (hu n)] using ha a⟩

variable [Fintype S] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
variable {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P] {β : Sensitivity}
variable {κ : Prior S} {v₀ : Valuation S}

/-- The squares of all potential outcomes over all dates are uniformly integrable
on the actual objective probability space. Only stationary marginals are used. -/
theorem ObjectiveSampling.uniformIntegrable_potential_sq (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    UniformIntegrable (fun j : ℕ × A => fun x => (X.potential j.1 j.2 x)^2) 1 P := by
  let Z (k : ℕ) (a : A) (x : Ω) := X.potential k a x ^ 2
  have h0 : UniformIntegrable (Z 0) 1 P :=
    uniformIntegrable_finite le_rfl (by simp) fun a =>
      memLp_one_iff_integrable.mpr ((h.potentialLaw 0 a).integrable_comp (hm.squareIntegrable a))
  refine uniformIntegrable_of le_rfl (by simp) (fun j => ((h.potentialMeasurable _ _).pow_const 2).aestronglyMeasurable) ?_
  intro ε hε
  obtain ⟨C, hC⟩ := h0.spec (by simp) (by simp) hε
  refine ⟨C, fun j => ?_⟩
  let g := {r : ℝ | C ≤ ‖r^2‖₊}.indicator (fun r : ℝ => r^2)
  have hg : Measurable g := (measurable_id.pow_const 2).indicator
    (measurableSet_le measurable_const (measurable_id.pow_const 2).nnNorm)
  have hid := ((h.potentialLaw j.1 j.2).identDistrib (h.potentialLaw 0 j.2)).comp hg
  have he (k : ℕ) (a : A) : (g ∘ X.potential k a) = {x | C ≤ ‖Z k a x‖₊}.indicator (Z k a) := by
    funext x
    change (if C ≤ ‖Z k a x‖₊ then Z k a x else 0) = _
    by_cases hx : C ≤ ‖Z k a x‖₊ <;> simp [Set.indicator, hx]
  simpa only [he] using (hid.eLpNorm_eq (p := 1)).trans_le (by simpa only [he] using hC j.2)

end CQL.Probability
