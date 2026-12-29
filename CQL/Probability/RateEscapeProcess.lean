module

public import CQL.Probability.EscapeProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Escape with a constant fraction of the harmonic gain

The jump can absorb an inverse positive drift rate. The actual recursion is
unchanged when we multiply its gain by that rate. The uniform cost of the
fixed-scale comparison then includes the square of the rate. This extension
is needed for the centered December E.1(v) example just above sensitivity 8.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.Escape

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {W R : ℕ → Ω → ℝ × ℝ}
  {U : ℕ → Ω → ℝ} {G : ℕ → Set Ω} {χ b K C s : ℝ}

/-- The gain is s/(χ+n+1). All moment bounds refer to the matching
rescaled increments. The process W is observed before the next draw. -/
structure RateProcess (P : Measure Ω) (F : Filtration ℕ mΩ) (W R : ℕ → Ω → ℝ × ℝ)
    (U : ℕ → Ω → ℝ) (G : ℕ → Set Ω) (χ b K C s : ℝ) : Prop where
  positive : 0 < s
  small : s ≤ 1
  prior : 0 < χ
  excite : 0 < b
  variance : 0 ≤ K
  error : 0 ≤ C
  history : ∀ n, Measurable[F n] (W n)
  good : ∀ n, MeasurableSet[F n] (G n)
  state : ∀ n, MemLp (W n) 2 P
  jump : ∀ n, MemLp (R n) 2 P
  track : ∀ n, Integrable (U n) P ∧ 0 ≤ᵐ[P] U n ∧
    (∫ x, U n x ∂P) ≤ C * (1 / (χ + n + 1))
  update : ∀ n, ∀ᵐ x ∂P, W (n+1) x = W n x + (s * (1 / (χ + n + 1))) • R n x
  bounds : ∀ n, ∀ᵐ x ∂P, x ∈ G n → LocalBound P (F n) (W n) (R n) (U n) b K x

private theorem rate_fixed_start (H : RateProcess P F W R U G χ b K C s) (N : ℕ) :
    ∀ᵐ x ∂P, (∀ n ≥ N, x ∈ G n) → ¬ Tendsto (fun n => W n x) atTop (𝓝 0) := by
  let S (n : ℕ) : Set Ω := {x | ∀ j, N ≤ j → j ≤ n → x ∈ G j}
  let t := chooseScale H.excite H.variance
  have hW (n : ℕ) : Measurable (W n) := (H.history n).mono (F.le n) le_rfl
  have hS (n : ℕ) : MeasurableSet[F n] (S n) := by
    change MeasurableSet[F n] {x | ∀ j, N ≤ j → j ≤ n → x ∈ G j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun hj => F.mono hj _ (H.good j)
  have hsp := H.positive
  have hc : 0 < t.η * b / 2 * s^2 :=
    mul_pos (div_pos (mul_pos t.η_pos H.excite) zero_lt_two) (by positivity)
  suffices hh : ∀ᵐ x ∂P, (∀ n ≥ N, x ∈ S n) →
      ¬ Tendsto (fun n => W n x) atTop (𝓝 0) by
    filter_upwards [hh] with x hx h
    exact hx fun _ _ j hj _ => h j hj
  refine escape_limit H.prior t.γ_pos hc (mul_nonneg zero_le_two H.error)
    hW (fun n => F.le n _ (hS n)) ?_
  intro n hn q hq hqh
  have hχ := H.prior
  let h := 1 / (χ + n + 1)
  have hp : 0 < h := by unfold h; positivity
  have h1 : h ≤ 1 := by
    unfold h
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hT : S (n+1) ⊆ S n := fun _ hx j hj hj' => hx j hj (hj'.trans (Nat.le_succ n))
  obtain ⟨hu,hu',huC⟩ := H.track n
  have hb : ∀ᵐ x ∂P, x ∈ S n → LocalBound P (F n) (W n) (R n) (U n) b K x := by
    filter_upwards [H.bounds n] with x hx hxn
    exact hx (hxn n hn le_rfl)
  have hs : s * h ≤ h := mul_le_of_le_one_left hp.le H.small
  have hscale : q * (s * h) ≤ t.γ := (mul_le_mul_of_nonneg_left hs hq.le).trans hqh
  have step := t.decrease H.variance hq.le (mul_pos hsp hp).le (hs.trans h1) hscale
    (F.le n) (hS n) hT (H.history n) (hW (n+1)) (H.state n) (H.jump n)
    hu hu' (H.update n) hb
  rw [show t.η * b / 2 * q * (s * h)^2 = t.η * b / 2 * s^2 * q * h^2 by ring] at step
  apply step.trans
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left huC (show 0 ≤ 2 * Real.sqrt (s * h) by positivity))
  have hsqrt := Real.sqrt_le_sqrt hs
  have hC := H.error
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt zero_le_two)
    (show 0 ≤ C * h by positivity))
  exact le_of_eq (by unfold h; ring)

/-- Almost surely, eventual residence excludes convergence to the center.
The residence time is allowed to be random. -/
theorem RateProcess.avoid_zero (H : RateProcess P F W R U G χ b K C s) :
    ∀ᵐ x ∂P, (∀ᶠ n in atTop, x ∈ G n) → ¬ Tendsto (fun n => W n x) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.2 (rate_fixed_start H)] with x hx h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact hx N hN

end CQL.Escape
