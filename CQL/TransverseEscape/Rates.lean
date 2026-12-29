module

public import CQL.TransverseEscape.MatrixBounds
public import CQL.TransverseEscape.Stopped

/-!
# Uniform bounds for the stopped one-step matrices

December 24, Appendix A, lines 2596–2600 and 2612–2633.
The deterministic chart controls the matrix on survival. The identity
on the complementary event keeps the inverse norm at most one, even
after an arbitrarily large exit jump.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω}

/-- Product data on the whole sample space, with the strict contraction
required only up to the first exit. -/
structure Rates (ℱ : Filtration ℕ mΩ) (H : ℕ → Set Ω) (n : ℕ)
    (B : ℕ → Ω → U →L[ℝ] U) (χ d K : ℝ) : Prop where
  prior : 0 < χ
  rate : 0 < d
  bound : 0 < K
  known : ∀ i, MeasurableSet[ℱ i] (H i)
  predictable : ∀ i ≥ n, StronglyMeasurable[ℱ i] (B i)
  invertible : ∀ i ≥ n, ∀ x, (B i x).IsInvertible
  upper : ∀ i ≥ n, ∀ x, ‖B i x‖ ≤ 1 + K * gain χ i
  contracts : ∀ i ≥ n, ∀ x, ‖(B i x).inverse‖ ≤ 1
  active : ∀ i ≥ n, ∀ x ∈ alive H n i, ‖(B i x).inverse‖ ≤ (1+d*gain χ i)⁻¹

variable {ℱ : Filtration ℕ mΩ} {n k : ℕ} {χ d K r : ℝ}

theorem Chart.rates [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ U]
    {F : E → E} {p : E} {Y : E → U} {A : E → U →L[ℝ] U} {W : ℕ → Ω → E}
    (h : Chart F p Y A d K r) (hχ : 0 < χ)
    (hw : ∀ i, StronglyMeasurable[ℱ i] (W i)) (n : ℕ) :
    Rates ℱ (inBall W p r) n (stepMatrix (inBall W p r) n χ A W) χ d K := by
  classical
  let H := inBall W p r
  let B := stepMatrix H n χ A W
  have hh : ∀ i, MeasurableSet[ℱ i] (H i) := inBall_known hw
  have hd := h.rate
  have hK := h.bound
  have ha (i : ℕ) (hi : n ≤ i) (x : Ω) (hx : x ∈ alive H n i) :
      (B i x).IsInvertible ∧ ‖(B i x).inverse‖ ≤ (1+d*gain χ i)⁻¹ := by
    have hg := gain_pos hχ i
    dsimp only [B, stepMatrix]
    rw [ite_eq_left hx]
    exact invertible_of_lower (by positivity)
      (fun u => ((h.local_data _ (alive_now hx hi)).2.2.2 _ hg.le u).1)
  have hc (i : ℕ) (hi : n ≤ i) (x : Ω) :
      (B i x).IsInvertible ∧ ‖(B i x).inverse‖ ≤ 1 := by
    by_cases hx : x ∈ alive H n i
    · have hg := gain_pos hχ i
      exact ⟨(ha i hi x hx).1, (ha i hi x hx).2.trans
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))⟩
    · dsimp only [B, stepMatrix]
      rw [ite_eq_right hx]
      simpa only [inv_one] using (invertible_of_lower (L := ContinuousLinearMap.id ℝ U)
        zero_lt_one (fun u => (one_mul ‖u‖).le))
  refine ⟨hχ, hd, hK, hh, ?_, fun i hi x => (hc i hi x).1, ?_,
    fun i hi x => (hc i hi x).2, fun i hi x hx => (ha i hi x hx).2⟩
  · intro i _
    have ht : Continuous (fun w => euler (gain χ i) (A w)) :=
      continuous_const.add (h.continuous.const_smul (gain χ i))
    exact (ht.comp_stronglyMeasurable (hw i)).piecewise (alive_known hh n i)
      stronglyMeasurable_const
  · intro i hi x
    have hg := gain_pos hχ i
    by_cases hx : x ∈ alive H n i
    · rw [stepMatrix, ite_eq_left hx]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        (fun u => ((h.local_data _ (alive_now hx hi)).2.2.2 _ hg.le u).2)
    · rw [stepMatrix, ite_eq_right hx]
      exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (by positivity))

end CQL.TransverseEscape
