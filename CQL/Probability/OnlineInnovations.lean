module

public import CQL.Probability.CalendarSums
public import Mathlib.Probability.CondVar
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Signed reward innovations on a pre-menu filtration

Appendix F.5, lines 3972–4021, PDF pp. 99–100. The conditional second
moment is taken before the menu. The signed reward need only be measurable
by the following period. The averaging clock is ordinary calendar time.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace CQL.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional centering preserves the upper second-moment bound. -/
theorem onlineInnovation_moments {F : MeasurableSpace Ω} (hF : F ≤ mΩ)
    {r : Ω → ℝ} (hL : MemLp r 2 P) {M : ℝ} (hM : P[r ^ 2 | F] ≤ᵐ[P] fun _ => M) :
    let d := r - P[r | F]
    MemLp d 2 P ∧ (P[d | F] =ᵐ[P] 0) ∧ (P[d ^ 2 | F] ≤ᵐ[P] fun _ => M) := by
  have hm := hL.condExp (m := F) one_le_two
  refine ⟨hL.sub hm, ?_, (condVar_ae_le_condExp_sq hF hL).trans hM⟩
  have hz := condExp_sub (m := F) (hL.integrable one_le_two) (hm.integrable one_le_two)
  rw [condExp_of_stronglyMeasurable hF stronglyMeasurable_condExp integrable_condExp] at hz
  simpa only [sub_self] using hz

/-- The signed harmonic innovation series converges and its ordinary calendar
average vanishes almost surely, for arbitrary adapted rewards with the stated
conditional square bound. -/
theorem onlineInnovation_strongLaw (F : Filtration ℕ mΩ) (r : ℕ → Ω → ℝ)
    (hnext : ∀ k, Measurable[F (k + 1)] (r k)) (hL : ∀ k, MemLp (r k) 2 P)
    {M : ℝ} (hM : ∀ k, P[(r k) ^ 2 | F k] ≤ᵐ[P] fun _ => M) :
    let d := fun k => r k - P[r k | F k]
    ∀ᵐ x ∂P, (∃ l : ℝ, Tendsto (fun n : ℕ =>
      ∑ k ∈ Finset.range n, d k x / ((k : ℝ) + 1)) atTop (𝓝 l)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, d k x) / (n : ℝ)) atTop (𝓝 0) := by
  let d := fun k => r k - P[r k | F k]
  have moments (k : ℕ) := onlineInnovation_moments (F.le k) (hL k) (hM k)
  have hd (k : ℕ) : Measurable[F (k + 1)] (d k) := (hnext k).sub
    (stronglyMeasurable_condExp.measurable.mono (F.mono (Nat.le_succ k)) le_rfl)
  have budget (k : ℕ) : (∫ x, d k x ^ 2 ∂P) ≤ M := by
    calc
      _ = ∫ x, P[(d k)^2 | F k] x ∂P := (integral_condExp (F.le k)).symm
      _ ≤ ∫ _ : Ω, M ∂P := integral_mono_ae integrable_condExp (integrable_const _) (moments k).2.2
      _ = M := by simp
  filter_upwards [ae_calendarLimits 0 le_rfl hd (fun k => (moments k).1)
    (fun k => (moments k).2.1) budget] with x hx
  exact ⟨hx.2.1, hx.2.2.1⟩

/-- An eventual upper bound on the conditional means and a vanishing average
innovation give both source limsups. Finite initial rewards of either sign are allowed. -/
theorem online_signed_limsups {r m : ℕ → ℝ} {c : ℝ} (hm : ∀ᶠ k in atTop, m k ≤ c)
    (hd : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (r k - m k)) / (n : ℝ))
      atTop (𝓝 0)) :
    limsup (fun k => (m k : EReal)) atTop ≤ (c : EReal) ∧
    limsup (fun n : ℕ => (((∑ k ∈ Finset.range n, r k) / (n : ℝ) : ℝ) : EReal))
      atTop ≤ (c : EReal) := by
  refine ⟨limsup_le_of_le (h := hm.mono fun _ hk => EReal.coe_le_coe hk), ?_⟩
  let upper := fun k => max (m k) c
  have hupper : Tendsto upper atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (hm.mono fun _ hk => (max_eq_right hk).symm)
  let bound := fun n : ℕ =>
    (∑ k ∈ Finset.range n, upper k) / (n : ℝ) +
    (∑ k ∈ Finset.range n, (r k - m k)) / (n : ℝ)
  have hbound : Tendsto bound atTop (𝓝 c) := by
    simpa only [bound, div_eq_inv_mul, add_zero] using hupper.cesaro.add hd
  have hle (n : ℕ) : (∑ k ∈ Finset.range n, r k) / (n : ℝ) ≤ bound n := by
    rw [show bound n = ((∑ k ∈ Finset.range n, upper k) +
      ∑ k ∈ Finset.range n, (r k - m k)) / (n : ℝ) by simp only [bound, add_div],
      ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun k _ => by linarith only [le_max_left (m k) c]
  exact (limsup_le_limsup (.of_forall fun n => EReal.coe_le_coe (hle n))).trans_eq
    (EReal.tendsto_coe.mpr hbound).limsup_eq

end CQL.Probability
