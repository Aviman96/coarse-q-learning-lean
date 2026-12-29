module

public import CQL.TransverseEscape.Terminal
public import CQL.TransverseEscape.Remainder

/-!
# Absolute bounds for the discounted error series

December 24, Appendix A, lines 2656–2661.
The inverse product is contractive also after exit. Absolute summability
therefore passes to the discounted errors, and the same conditional
little-o estimate controls the norm of their sum.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

section Series

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {n : ℕ} {χ d K r : ℝ} {B : ℕ → Ω → U →L[ℝ] U} {V R : ℕ → Ω → U}
    {W : ℕ → Ω → E} {Y : E → U} {A : E → U →L[ℝ] U}

/-- Sum of the discounted errors, with the factor at date `k+1`. -/
def weightedTail (n : ℕ) (B : ℕ → Ω → U →L[ℝ] U) (R : ℕ → Ω → U) (x : Ω) : U :=
  ∑' k : ℕ, if n ≤ k then weightedError n B R k x else 0

theorem Rates.weighted_abs (h : Rates ℱ H n B χ d K) {x : Ω}
    (hs : Summable (fun k : ℕ => if n ≤ k then ‖R k x‖ else 0)) :
    Summable (fun k : ℕ => ‖if n ≤ k then weightedError n B R k x else 0‖) ∧
    ‖weightedTail n B R x‖ ≤ normTotal n R x := by
  have he (k : ℕ) : ‖if n ≤ k then weightedError n B R k x else 0‖ ≤
      if n ≤ k then ‖R k x‖ else 0 := by
    split
    · exact ((discount n B (k+1) x).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (discount_contracts h.contracts _ _))
    exact (norm_zero (E := U)).le
  have ht := hs.of_nonneg_of_le (fun _ => norm_nonneg _) he
  exact ⟨ht, (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum he hs)⟩

/-- The telescoping identity on the event of no exit, with an absolute series. -/
theorem weighted_no_exit (h : Rates ℱ H n (stepMatrix H n χ A W) χ d K)
    (hy : ∀ i, ∀ x ∈ H i, ‖Y (W i x)‖ ≤ K) {x : Ω} (hx : x ∈ remains H n)
    {m : U} (hm : Tendsto (fun j => discountedPartial n
      (increment H n χ (stepMatrix H n χ A W) V) j x) atTop (𝓝 m))
    (hs : Summable (fun j : ℕ => if n ≤ j then ‖errorStep H n χ Y A W V j x‖ else 0)) :
    Y (W n x) + m =
      -weightedTail n (stepMatrix H n χ A W) (errorStep H n χ Y A W V) x := by
  let B := stepMatrix H n χ A W
  let R := errorStep H n χ Y A W V
  have ht := (no_exit_bound h hy hx hm hs).1
  have he : HasSum (fun k : ℕ => if n ≤ k then weightedError n B R k x else 0)
      (-(Y (W n x) + m)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm (h.weighted_abs hs).1]
    refine ht.congr (fun k => ?_)
    have hi : Finset.Ico n k = (Finset.range k).filter (fun i => n ≤ i) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, and_comm]
    rw [discountedPartial, hi, Finset.sum_filter]
  exact neg_injective (by rw [neg_neg]; exact he.tsum_eq.symm)

variable [FiniteDimensional ℝ U] {P : Measure Ω}

theorem Rates.weighted_integrable (h : Rates ℱ H n B χ d K)
    (hr : ∀ k ≥ n, StronglyMeasurable[ℱ (k+1)] (R k))
    (hs : ∀ᵐ x ∂P, Summable (fun k : ℕ => if n ≤ k then ‖R k x‖ else 0))
    (hi : Integrable (normTotal n R) P) :
    Integrable (weightedTail n B R) P ∧
    P[fun x => ‖weightedTail n B R x‖ | ℱ n] ≤ᵐ[P] P[normTotal n R | ℱ n] := by
  let L : ℕ → Ω → U := fun k x => if n ≤ k then weightedError n B R k x else 0
  have ha (k : ℕ) : StronglyMeasurable (L k) := by
    by_cases hk : n ≤ k
    · have hc : Continuous (fun z : (U →L[ℝ] U) × U => z.1 z.2) :=
        continuous_fst.clm_apply continuous_snd
      have hb := (discount_known h.predictable h.invertible k).mono (ℱ.le k)
      simp only [L, ite_eq_left hk, weightedError]
      exact hc.comp_stronglyMeasurable (hb.prodMk ((hr k hk).mono (ℱ.le _)))
    · simp only [L, ite_eq_right hk]
      exact stronglyMeasurable_const
  have hm : StronglyMeasurable (weightedTail n B R) := StronglyMeasurable.tsum ha
  have hu : ∀ᵐ x ∂P, ‖weightedTail n B R x‖ ≤ normTotal n R x :=
    hs.mono fun _ hx => (h.weighted_abs hx).2
  have he := hi.mono' hm.aestronglyMeasurable hu
  exact ⟨he, condExp_mono he.norm hi hu⟩

end Series

variable {Ω E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {F : E → E} {p : E} {Y : E → U} {A : E → U →L[ℝ] U}
    {d K r χ : ℝ} {W : ℕ → Ω → E} {V : ℕ → Ω → U} {n : ℕ}
variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace E] [MeasurableSpace U] [BorelSpace U]
    [FiniteDimensional ℝ U] {N Z : ℕ → Ω → E} {C : ℝ} {g : ℝ → ℝ}

/-- The expected norm of the discounted sum is uniformly little-o at the
initial history, by the bound on the sum of undiscounted norms. -/
theorem Chart.weighted_error_total (h : Chart F p Y A d K r) (hχ : 0 < χ)
    (hw : ∀ i, StronglyMeasurable[ℱ i] (W i))
    (hrec : ∀ᵐ x ∂P, ∀ i, W (i+1) x = W i x + gain χ i • (F (W i x) + N i x))
    (hT : ∀ i, TruncationBounds P (ℱ i) (ℱ (i+1)) (N i) (Z i)
      (fun x => fderiv ℝ Y (W i x) (N i x)) (V i) (truncationLevel i) C g)
    (hV : ∀ i x, V i x = fderiv ℝ Y (W i x) (Z i x))
    (hC : 0 < C) (hg : ∀ b, 0 ≤ g b) (hanti : Antitone g)
    (hlim : Tendsto g atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    let H := inBall W p r
    let B := fun n => stepMatrix H n χ A W
    let R := fun n => errorStep H n χ Y A W V
    let Q := fun n => weightedTail n (B n) (R n)
    ∀ᶠ n in atTop, Integrable (Q n) P ∧ ∀ᵐ x ∂P,
      P[fun y => ‖Q n y‖ | ℱ n] x ≤ ε / Real.sqrt (n : ℝ) := by
  intro H B R Q
  filter_upwards [h.error_total hχ hw hrec hT hV hC hg hanti hlim ε hε] with n he
  have hr (k : ℕ) (hk : n ≤ k) : StronglyMeasurable[ℱ (k+1)] (R n k) :=
    Remainder.known h hw (hT k).projectedTruncation.known.stronglyMeasurable hk
  obtain ⟨hi, hb⟩ := (h.rates hχ hw n).weighted_integrable hr he.1 he.2.1
  exact ⟨hi, hb.trans he.2.2⟩

end CQL.TransverseEscape
