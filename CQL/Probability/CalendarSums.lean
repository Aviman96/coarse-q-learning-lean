module

public import CQL.Probability.FrequencyLaw

/-! Appendix A.5, equations (A.10)–(A.11), pp. 50–51. Common-clock
martingales have chronologically convergent range sums. Kronecker's
lemma then gives both calendar averages, with and without prior mass. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace CQL.Probability

/-- Both harmonic series in calendar order and the two corresponding Cesàro limits. -/
def CalendarLimits (χ : ℝ) (u : ℕ → ℝ) : Prop :=
  (∃ L : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, u k / (χ + k + 1)) atTop (𝓝 L)) ∧
  (∃ L : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, u k / ((k : ℝ)+1)) atTop (𝓝 L)) ∧
  Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, u k) / (n : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, u k) / (χ + n)) atTop (𝓝 0)

/-- Changing a calendar denominator by a fixed prior mass preserves its limit. -/
theorem calendar_prior_denominator {f : ℕ → ℝ} {l : ℝ} (χ : ℝ)
    (h : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => f n / (χ + n)) atTop (𝓝 l) := by
  have hχ : Tendsto (fun n : ℕ => (n:ℝ)/(χ + n)) atTop (𝓝 1) := by
    simpa only [add_comm χ] using tendsto_natCast_div_add_atTop χ
  apply (show Tendsto _ atTop (𝓝 l) by simpa only [mul_one] using h.mul hχ).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℕ mΩ} {u : ℕ → Ω → ℝ}

/-- L² convergence inputs for any deterministic shift of the harmonic calendar. -/
theorem shifted_calendar_martingale (χ : ℝ) (hχ : 0 ≤ χ)
    (hm : ∀ k, Measurable[F (k+1)] (u k)) (hL : ∀ k, MemLp (u k) 2 P)
    (hz : ∀ k, P[u k | F k] =ᵐ[P] 0) {C : ℝ}
    (hb : ∀ k, (∫ x, u k x ^ 2 ∂P) ≤ C) :
    let w := fun k : ℕ => 1/(χ+k+1)
    let d := fun k => w k • u k
    Martingale (chronologicalSum d) F P ∧ (∀ n, MemLp (chronologicalSum d n) 2 P) ∧
    ∀ᵐ x ∂P, ∃ l, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, u k x / (χ + k + 1)) atTop (𝓝 l) := by
  let w (k : ℕ) := 1/(χ+k+1)
  let d (k : ℕ) := w k • u k
  have hC : 0 ≤ C := (integral_nonneg fun x => sq_nonneg (u 0 x)).trans (hb 0)
  have hd (k : ℕ) : Measurable[F (k+1)] (d k) := (hm k).const_smul _
  have h2 (k : ℕ) : MemLp (d k) 2 P := (hL k).const_smul _
  have hzero (k : ℕ) : P[d k | F k] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (μ := P) (w k) (u k) (F k), hz k] with x hd' hz'
    change P[d k | F k] x = w k * P[u k | F k] x at hd'
    change P[u k | F k] x = 0 at hz'
    simp [hd',hz']
  have hs : Summable (fun k => (w k)^2) := by
    apply ((Real.summable_one_div_nat_add_rpow (χ + 1) 2).2 (by norm_num)).congr
    intro n
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast]
    norm_num [w, div_pow, add_comm, add_left_comm, add_assoc]
  have hbudget (n : ℕ) : (∑ k ∈ Finset.range n, ∫ x, (d k x)^2 ∂P) ≤ ∑' k, (w k)^2 * C := by
    apply le_trans (b := ∑ k ∈ Finset.range n, (w k)^2 * C) ?_
      ((hs.mul_right C).sum_le_tsum _ fun k _ => mul_nonneg (sq_nonneg _) hC)
    refine Finset.sum_le_sum fun k _ => ?_
    change (∫ x, (w k * u k x)^2 ∂P) ≤ _
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb k) (sq_nonneg _)
  refine ⟨chronologicalSum_martingale hd h2 hzero, chronologicalSum_memLp h2, ?_⟩
  filter_upwards [chronologicalSum_ae_tendsto hd h2 hzero _ hbudget] with x hx
  simpa only [chronologicalSum, d, w, Pi.smul_apply, smul_eq_mul, one_div, div_eq_inv_mul, mul_one] using hx

/-- A single path has all the calendar limits for a fixed increment. -/
theorem ae_calendarLimits (χ : ℝ) (hχ : 0 ≤ χ)
    (hm : ∀ k, Measurable[F (k+1)] (u k)) (hL : ∀ k, MemLp (u k) 2 P)
    (hz : ∀ k, P[u k | F k] =ᵐ[P] 0) {C : ℝ} (hb : ∀ k, (∫ x, u k x ^ 2 ∂P) ≤ C) :
    ∀ᵐ x ∂P, CalendarLimits χ (fun k => u k x) := by
  filter_upwards [(shifted_calendar_martingale χ hχ hm hL hz hb).2.2,
    (shifted_calendar_martingale 0 le_rfl hm hL hz hb).2.2] with x hχ' h₀
  simp only [zero_add] at h₀
  obtain ⟨L,hL'⟩ := h₀
  have ha := kronecker_calendar (fun k => u k x) hL'
  exact ⟨hχ', ⟨L,hL'⟩, ha, calendar_prior_denominator χ ha⟩

end CQL.Probability
