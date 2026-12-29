module

public import CQL.TransverseEscape.RemainderStep
public import CQL.TransverseEscape.RemainderSeries
public import CQL.TransverseEscape.RemainderConditional

/-!
# Conditional expected absolute error after stopping

December 24, Appendix A, physical page 59, lines 2612–2625.
The estimates are global in the initial history. In particular they
hold on every history with the initial state inside the chart ball.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open MeasureTheory Filter Set
open scoped Topology

variable {Ω E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {F : E → E} {p : E} {Y : E → U} {A : E → U →L[ℝ] U}
    {d K r χ : ℝ} {W : ℕ → Ω → E} {V : ℕ → Ω → U} {n : ℕ}
variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace E] [MeasurableSpace U] [BorelSpace U]
    [FiniteDimensional ℝ U] {N Z : ℕ → Ω → E} {C : ℝ} {g : ℝ → ℝ}

/-- A quantitative estimate for every positive starting date. -/
theorem Chart.error_total_le (h : Chart F p Y A d K r) (hχ : 0 < χ)
    (hw : ∀ i, StronglyMeasurable[ℱ i] (W i))
    (hrec : ∀ᵐ x ∂P, ∀ i, W (i+1) x = W i x + gain χ i • (F (W i x) + N i x))
    (hT : ∀ i, TruncationBounds P (ℱ i) (ℱ (i+1)) (N i) (Z i)
      (fun x => fderiv ℝ Y (W i x) (N i x)) (V i) (truncationLevel i) C g)
    (hV : ∀ i x, V i x = fderiv ℝ Y (W i x) (Z i x))
    (hC : 0 < C) (hg : ∀ b, 0 ≤ g b) (hanti : Antitone g) (hn : 1 ≤ n) :
    let R := errorStep (inBall W p r) n χ Y A W V
    (∀ᵐ x ∂P, Summable (fun k : ℕ => if n ≤ k then ‖R k x‖ else 0)) ∧
    Integrable (normTotal n R) P ∧ ∀ᵐ x ∂P,
      P[normTotal n R | ℱ n] x ≤ Remainder.numerator K C g n / Real.sqrt (n : ℝ) := by
  intro R
  have hm := Remainder.numerator_nonneg h.bound hC hg n
  refine Remainder.norm_series (v := fun k => Remainder.numerator K C g n *
    Remainder.difference k) (fun k hnk => ?_) (Remainder.hasSum_differences hm hn)
  obtain ⟨hi,hb⟩ := h.error_step hχ hw hrec hT hV hnk
  refine ⟨hi,?_⟩
  filter_upwards [hb] with x hx
  exact hx.trans (Remainder.step_le hχ h.bound hC hg hanti hn hnk)

/-- The conditional expected norm sum is uniformly little-o of
`1 / √n`, including the step crossing the boundary. -/
theorem Chart.error_total (h : Chart F p Y A d K r) (hχ : 0 < χ)
    (hw : ∀ i, StronglyMeasurable[ℱ i] (W i))
    (hrec : ∀ᵐ x ∂P, ∀ i, W (i+1) x = W i x + gain χ i • (F (W i x) + N i x))
    (hT : ∀ i, TruncationBounds P (ℱ i) (ℱ (i+1)) (N i) (Z i)
      (fun x => fderiv ℝ Y (W i x) (N i x)) (V i) (truncationLevel i) C g)
    (hV : ∀ i x, V i x = fderiv ℝ Y (W i x) (Z i x))
    (hC : 0 < C) (hg : ∀ b, 0 ≤ g b) (hanti : Antitone g)
    (hlim : Tendsto g atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    let R := fun n => errorStep (inBall W p r) n χ Y A W V
    ∀ᶠ n in atTop, (∀ᵐ x ∂P, Summable (fun k : ℕ => if n ≤ k then ‖R n k x‖ else 0)) ∧
      Integrable (normTotal n (R n)) P ∧ ∀ᵐ x ∂P,
        P[normTotal n (R n) | ℱ n] x ≤ ε / Real.sqrt (n : ℝ) := by
  intro R
  have hl := Remainder.numerator_tendsto K C hlim
  filter_upwards [eventually_ge_atTop 1,hl.eventually (gt_mem_nhds hε)] with n hn hs
  obtain ⟨ha,hi,hb⟩ := h.error_total_le hχ hw hrec hT hV hC hg hanti hn
  refine ⟨ha,hi,?_⟩
  filter_upwards [hb] with x hx
  exact hx.trans (div_le_div_of_nonneg_right hs.le (Real.sqrt_nonneg _))

end CQL.TransverseEscape
