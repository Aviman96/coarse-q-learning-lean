module

public import CQL.Probability.EscapeErrorTelescope
public import CQL.Probability.EscapeErrorEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean-square decay of the three stochastic affine discrepancies

December 24, E.2(iii) and Main Theorem 7(iii). The denominator at date n
is χ+n, while the next observation has weight 1/(χ+n+1). The comparison
below handles n = 0 for every strictly positive retained prior mass χ.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CQL.Cycling.Robust
open Probability

private theorem error_sq_bound (θ : Θ) (z p N : State) {a χ : ℝ} (ha : 0 < a) (hχ : 0 < χ)
    (h : a • θ.escapeDiscrepancy z =
      χ • θ.escapeDiscrepancy p + θ.escapeErrorLinear N) :
    θ.escapeError z ^ 2 ≤
      (2 * (χ * θ.escapeError p)^2 + 2 * ‖θ.escapeErrorLinear‖^2 * pairedEnergy N) / a^2 := by
  let L := θ.escapeErrorLinear
  have he : a * θ.escapeError z ≤ χ * θ.escapeError p + ‖L‖ * ‖N‖ := by
    calc
      _ = ‖a • θ.escapeDiscrepancy z‖ := by
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        rfl
      _ ≤ ‖χ • θ.escapeDiscrepancy p‖ + ‖L N‖ := by rw [h]; exact norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_of_nonneg hχ.le]
        exact add_le_add le_rfl (L.le_opNorm N)
  rw [le_div_iff₀ (sq_pos_of_pos ha)]
  calc
    _ = (a * θ.escapeError z)^2 := by ring
    _ ≤ (χ * θ.escapeError p + ‖L‖ * ‖N‖)^2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le (θ.escapeError_nonneg _)) he 2
    _ ≤ 2 * (χ * θ.escapeError p)^2 + 2 * ‖L‖^2 * pairedEnergy N := by
      linarith only [sq_nonneg (χ * θ.escapeError p - ‖L‖ * ‖N‖),
        mul_le_mul_of_nonneg_left (norm_sq_le_pairedEnergy N) (sq_nonneg ‖L‖)]

private theorem error_gain_bound {χ t : ℝ} (hχ : 0 < χ) (ht : 0 ≤ t) (b c M : ℝ) :
    (2 * (χ*b)^2 + 2 * c^2 * (t * (1+M))) / (χ+t)^2 ≤
      ((2 * χ * b^2 + 2 * c^2 * (1+|M|)) * (1+1/χ)) * (1 / (χ+t+1)) := by
  let B := 2 * χ * b^2 + 2 * c^2 * (1+|M|)
  have hp := add_pos_of_pos_of_nonneg hχ ht
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : t * (1+M) ≤ (χ+t) * (1+|M|) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (le_abs_self M) 1) ht).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hχ.le) (by positivity))
  calc
    _ ≤ B * (χ+t) / (χ+t)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold B
      linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg c),
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht : χ ≤ χ + t)
          (mul_nonneg hχ.le (sq_nonneg b))]
    _ = B / (χ+t) := by
      rw [sq, mul_div_mul_right _ _ hp.ne']
    _ ≤ B * (1+1/χ) * (1 / (χ+t+1)) := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp (add_pos hp zero_lt_one), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      rw [add_mul, one_mul, one_div, inv_mul_eq_div]
      exact add_le_add_right ((one_le_div hχ).mpr (le_add_of_nonneg_right ht)) _

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {β : Sensitivity} {κ : Prior S}
  {v₀ : Valuation S} {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}
  {θ : Θ} {e : D.ActiveClass ≃ Classes}

/-- For arbitrary retained priors and signed initial valuations, the expected
squared sup norm of (E.16) is at most a constant times the next common gain.
No neighborhood or large-sensitivity hypothesis is required. -/
theorem escapeError_moments (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun x => θ.escapeError (escapeState D e X κ v₀ n x)^2) P ∧
        (∫ x, θ.escapeError (escapeState D e X κ v₀ n x)^2 ∂P) ≤
          C * commonGain (retainedPrior D κ) n := by
  let := D.reducedSupport.nonempty_class
  let χ := priorMass (retainedPrior D κ)
  have hχ : 0 < χ := priorMass_pos _
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
  let p := escapeState D e X κ v₀ 0 x₀
  let b := θ.escapeError p
  let c := ‖θ.escapeErrorLinear‖
  refine ⟨(2 * χ * b^2 + 2 * c^2 * (1+|M₂|)) * (1+1/χ), by positivity, ?_⟩
  intro n
  let z := escapeState D e X κ v₀ n
  let N := fun x => ∑ k ∈ Finset.range n, escapeNoise D e X β κ v₀ k x
  let f := fun x => θ.escapeError (z x)^2
  let g := fun x => (2 * (χ*b)^2 + 2 * c^2 * pairedEnergy (N x)) / (χ+n)^2
  obtain ⟨hi,hb⟩ := escapeNoise_energy hs hm e n
  have hg : Integrable g P :=
    ((integrable_const (2 * (χ*b)^2)).add (hi.const_mul (2 * c^2))).div_const _
  have hfg (x : Ω) : f x ≤ g x := by
    have hh := escapeDiscrepancy_telescope ht X β κ v₀ n x
    dsimp only at hh
    rw [escapeState_zero D e X κ v₀ x x₀] at hh
    exact error_sq_bound θ (z x) p (N x) (priorMass_add_time_pos _ n) hχ hh
  have hf : Integrable f P := by
    have hz : Measurable z := (escapeState_measurable hs e n).mono (hs.filtration.le _) le_rfl
    refine hg.mono' ((θ.continuous_escapeError.measurable.comp hz).pow_const
      (2 : ℕ)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f x from sq_nonneg _)]
    exact hfg x
  refine ⟨hf, (integral_mono hf hg hfg).trans ?_⟩
  unfold g
  rw [integral_div, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (by positivity))) (sq_nonneg _)).trans
      (error_gain_bound hχ (Nat.cast_nonneg n) b c M₂)

end CQL.Cycling.Robust
