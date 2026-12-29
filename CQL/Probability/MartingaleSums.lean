module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Chronological sums of square-integrable martingale differences

The partial sum at time `n` uses exactly the increments dated strictly before `n`.
For Appendix A, Lemma A.3, lines 243–264, PDF pp. 49–50.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace CQL.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}

/-- Partial sums in the natural order of the periods. -/
def chronologicalSum (d : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, d k x

omit mΩ in
theorem chronologicalSum_succ (d : ℕ → Ω → ℝ) (n : ℕ) :
    chronologicalSum d (n + 1) = chronologicalSum d n + d n := by
  funext x
  exact Finset.sum_range_succ _ _

omit [IsProbabilityMeasure P] in
theorem chronologicalSum_memLp (h : ∀ k, MemLp (d k) 2 P) (n : ℕ) :
    MemLp (chronologicalSum d n) 2 P := by
  induction n with
  | zero =>
    have heq : chronologicalSum d 0 = 0 := funext fun x => by simp [chronologicalSum]
    rw [heq]
    exact MemLp.zero
  | succ n ih => rw [chronologicalSum_succ]; exact ih.add (h n)

theorem chronologicalSum_adapted (hd : ∀ k, Measurable[F (k + 1)] (d k)) :
    StronglyAdapted F (chronologicalSum d) := by
  intro n
  induction n with
  | zero =>
    have heq : chronologicalSum d 0 = 0 := funext fun x => by simp [chronologicalSum]
    rw [heq]
    exact stronglyMeasurable_zero
  | succ n ih =>
    rw [chronologicalSum_succ]
    exact (ih.mono (F.mono (Nat.le_succ n))).add (hd n).stronglyMeasurable

theorem chronologicalSum_martingale (hd : ∀ k, Measurable[F (k + 1)] (d k))
    (hL : ∀ k, MemLp (d k) 2 P) (hzero : ∀ k, P[d k | F k] =ᵐ[P] 0) :
    Martingale (chronologicalSum d) F P := by
  apply martingale_of_condExp_sub_eq_zero_nat (chronologicalSum_adapted hd)
    (fun n => (chronologicalSum_memLp hL n).integrable one_le_two)
  intro n
  simpa only [chronologicalSum_succ, add_sub_cancel_left] using hzero n

/-- Orthogonality with the accumulated past gives equality of the finite variance budgets. -/
theorem chronologicalSum_integral_sq (hd : ∀ k, Measurable[F (k + 1)] (d k))
    (hL : ∀ k, MemLp (d k) 2 P) (hzero : ∀ k, P[d k | F k] =ᵐ[P] 0) (n : ℕ) :
    (∫ x, chronologicalSum d n x ^ 2 ∂P) = ∑ k ∈ Finset.range n, ∫ x, d k x ^ 2 ∂P := by
  induction n with
  | zero => simp [chronologicalSum]
  | succ n ih =>
    let a := chronologicalSum d n
    let b := d n
    have ha : MemLp a 2 P := chronologicalSum_memLp hL n
    have hb : MemLp b 2 P := hL n
    have hab : Integrable (a * b) P := ha.integrable_mul hb
    have hcross : (∫ x, a x * b x ∂P) = 0 := by
      calc
        _ = ∫ x, P[a * b | F n] x ∂P := (integral_condExp (F.le n)).symm
        _ = ∫ _ : Ω, (0 : ℝ) ∂P := by
          apply integral_congr_ae
          filter_upwards [condExp_mul_of_stronglyMeasurable_left (chronologicalSum_adapted hd n)
            hab (hb.integrable one_le_two), hzero n] with x hx hz
          change P[a * b | F n] x = a x * (P[b | F n] x) at hx
          change P[b | F n] x = 0 at hz
          simp only [hx, hz, mul_zero]
        _ = 0 := by simp
    rw [Finset.sum_range_succ, ← ih]
    change (∫ x, chronologicalSum d (n + 1) x ^ 2 ∂P) =
      (∫ x, a x ^ 2 ∂P) + ∫ x, b x ^ 2 ∂P
    have hexpand (x : Ω) : chronologicalSum d (n + 1) x ^ 2 =
        (a x ^ 2 + 2 * (a x * b x)) + b x ^ 2 := by
      rw [chronologicalSum_succ]
      change (a x + b x) ^ 2 = _
      ring
    simp_rw [hexpand]
    have hprod : Integrable (fun x => 2 * (a x * b x)) P := hab.const_mul 2
    have hadd : Integrable (fun x => a x ^ 2 + 2 * (a x * b x)) P :=
      ha.integrable_sq.add hprod
    rw [integral_add hadd hb.integrable_sq, integral_add ha.integrable_sq hprod,
      integral_const_mul, hcross]
    ring

/-- Doob convergence under a uniform upper bound on the finite sums of second moments.
The conclusion is convergence of ordered partial sums of a signed series. -/
theorem chronologicalSum_ae_tendsto (hd : ∀ k, Measurable[F (k + 1)] (d k))
    (hL : ∀ k, MemLp (d k) 2 P) (hzero : ∀ k, P[d k | F k] =ᵐ[P] 0) (C : ℝ)
    (hC : ∀ n, (∑ k ∈ Finset.range n, ∫ x, d k x ^ 2 ∂P) ≤ C) :
    ∀ᵐ x ∂P, ∃ l : ℝ, Tendsto (fun n => chronologicalSum d n x) atTop (𝓝 l) := by
  apply (chronologicalSum_martingale hd hL hzero).submartingale.exists_ae_tendsto_of_bdd
  apply lt_of_le_of_lt (b := ENNReal.ofReal (1 + C)) (iSup_le fun n => ?_) ENNReal.ofReal_lt_top
  have h := chronologicalSum_memLp hL n
  rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable one_le_two)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x, 1 + chronologicalSum d n x ^ 2 ∂P := by
      apply integral_mono (h.integrable one_le_two).norm ((integrable_const _).add h.integrable_sq)
      intro x
      change ‖chronologicalSum d n x‖ ≤ 1 + chronologicalSum d n x ^ 2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|chronologicalSum d n x| - 1), sq_abs (chronologicalSum d n x)]
    _ ≤ 1 + C := by
      rw [integral_add (integrable_const _) h.integrable_sq, integral_const,
        probReal_univ, one_smul, chronologicalSum_integral_sq hd hL hzero]
      exact add_le_add_right (hC n) 1

end CQL.Probability
