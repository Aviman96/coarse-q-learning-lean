module

public import CQL.Probability.EscapeConditional
public import CQL.Probability.EscapeLimit
public import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-root escape with a mean-square tracking error

The projected coordinates need only point outward on the current good
history event, and this event can depend on additional adapted statistics.
The conclusion excludes convergence to zero together with eventual
residence in those events. It does not impose a rate of convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.Escape

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {W R : ℕ → Ω → ℝ × ℝ}
  {U : ℕ → Ω → ℝ} {G : ℕ → Set Ω} {χ b K C : ℝ}

/-- The gain uses prior mass χ. All moment bounds are on raw projected
increments. The process W is observed before the next draw. -/
structure Process (P : Measure Ω) (F : Filtration ℕ mΩ) (W R : ℕ → Ω → ℝ × ℝ)
    (U : ℕ → Ω → ℝ) (G : ℕ → Set Ω) (χ b K C : ℝ) : Prop where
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
  update : ∀ n, ∀ᵐ x ∂P, W (n+1) x = W n x + (1 / (χ + n + 1)) • R n x
  bounds : ∀ n, ∀ᵐ x ∂P, x ∈ G n → LocalBound P (F n) (W n) (R n) (U n) b K x

private theorem fixed_start (H : Process P F W R U G χ b K C) (N : ℕ) :
    ∀ᵐ x ∂P, (∀ n ≥ N, x ∈ G n) → ¬ Tendsto (fun n => W n x) atTop (𝓝 0) := by
  let S (n : ℕ) : Set Ω := {x | ∀ j, N ≤ j → j ≤ n → x ∈ G j}
  let t := chooseScale H.excite H.variance
  have hW (n : ℕ) : Measurable (W n) := (H.history n).mono (F.le n) le_rfl
  have hS (n : ℕ) : MeasurableSet[F n] (S n) := by
    change MeasurableSet[F n] {x | ∀ j, N ≤ j → j ≤ n → x ∈ G j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun hj => F.mono hj _ (H.good j)
  have hc : 0 < t.η * b / 2 := div_pos (mul_pos t.η_pos H.excite) zero_lt_two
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
  apply le_trans (t.decrease H.variance hq.le hp.le h1 hqh (F.le n) (hS n) hT (H.history n)
    (hW (n+1)) (H.state n) (H.jump n) hu hu' (H.update n) hb)
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left huC (show 0 ≤ 2 * Real.sqrt h by positivity))
  exact le_of_eq (by unfold h; ring)

/-- Almost surely, eventual residence excludes convergence to the center.
The residence time is allowed to be random. -/
theorem Process.avoid_zero (H : Process P F W R U G χ b K C) :
    ∀ᵐ x ∂P, (∀ᶠ n in atTop, x ∈ G n) → ¬ Tendsto (fun n => W n x) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.2 (fixed_start H)] with x hx h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact hx N hN

end CQL.Escape
