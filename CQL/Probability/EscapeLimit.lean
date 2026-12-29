module

public import CQL.Math.EscapePotential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Analysis.PSeries

/-!
# Escape from a vanishing two-dimensional coordinate

A limit argument for the December 24 manuscript, E.2(iii), line 5499.
At a fixed date, freeze the scale for dominated convergence. Then let
the scale increase with the date to obtain a harmonic contradiction.
The integrated one-step bound is an explicit hypothesis.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace CQL.Escape
namespace Limit

private def step (χ : ℝ) (n : ℕ) : ℝ := 1 / (χ + n + 1)

private def tail (χ C : ℝ) (n : ℕ) : ℝ := 4 * C * Real.sqrt (step χ n)

private theorem step_pos {χ : ℝ} (hχ : 0 < χ) (n : ℕ) : 0 < step χ n := by
  unfold step
  positivity

private theorem tail_nonneg {χ C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ tail χ C n := by
  unfold tail
  positivity

private theorem tail_zero (χ C : ℝ) : Tendsto (tail χ C) atTop (𝓝 0) := by
  have ht : Tendsto (step χ) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1
      (tendsto_atTop_add_const_left atTop χ tendsto_natCast_atTop_atTop)).const_div_atTop 1
  unfold tail
  simpa only [Real.sqrt_zero, mul_zero] using ht.sqrt.const_mul (4 * C)

/-- An explicit telescoping majorant for the integrated error. -/
private theorem tail_drop {χ C : ℝ} (hχ : 0 < χ) (hC : 0 ≤ C) (n : ℕ) :
    C * Real.sqrt (step χ n) * step χ n + tail χ C (n+1) ≤ tail χ C n := by
  have hp := step_pos hχ n
  have hp' := step_pos hχ (n+1)
  have he : step χ n - step χ (n+1) = step χ n * step χ (n+1) := by
    simp only [step, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hle : step χ n ≤ 2 * step χ (n+1) := by
    simp only [step, Nat.cast_add, Nat.cast_one]
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hχ, Nat.cast_nonneg (α := ℝ) n]
  let a := Real.sqrt (step χ n)
  let b := Real.sqrt (step χ (n+1))
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have ha2 : a ^ 2 = step χ n := Real.sq_sqrt hp.le
  have hab : a ^ 2 - b ^ 2 = step χ n * step χ (n+1) := by
    rw [ha2, show b ^ 2 = step χ (n+1) from Real.sq_sqrt hp'.le, he]
  have hs : step χ n * a ≤ 4 * (a - b) := by
    apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc, ← sq, ha2]
    linarith only [mul_le_mul_of_nonneg_left hle hp.le, hab, sq_nonneg (a - b)]
  change C * a * step χ n + 4 * C * b ≤ 4 * C * a
  linarith only [mul_le_mul_of_nonneg_left hs hC]

/-- A nonnegative sequence cannot lose a positive multiple of every
harmonic step beyond some deterministic index. -/
private theorem no_drop {χ d : ℝ} {a : ℕ → ℝ} (hχ : 0 < χ) (hd : 0 < d)
    (ha : ∀ n, 0 ≤ a n) (h : ∀ᶠ n in atTop, a (n+1) + d * step χ n ≤ a n) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hn : ¬ Summable (fun n => step χ (N+n)) := by
    intro hs
    have hs' : Summable (fun n : ℕ => 1 / |(n:ℝ) + (χ + N + 1)| ^ (1:ℝ)) :=
      hs.congr fun n => by
        rw [Real.rpow_one, abs_of_pos (by positivity), step, Nat.cast_add]
        ring
    exact (lt_irrefl (1:ℝ)) ((Real.summable_one_div_nat_add_rpow _ _).1 hs')
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun n => step χ (N+n)) (fun _ => (step_pos hχ _).le)).mp hn
  have hb (k : ℕ) :
      a (N+k) + d * ∑ i ∈ Finset.range k, step χ (N+i) ≤ a N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← Nat.add_assoc]
      linarith only [ih, hN (N+k) (Nat.le_add_right _ _)]
  obtain ⟨k,hk⟩ := (ht.eventually_gt_atTop (a N / d)).exists
  rw [div_lt_iff₀ hd, mul_comm] at hk
  exact hk.not_ge ((le_add_of_nonneg_left (ha (N+k))).trans (hb k))

/-- A fixed scale gives a lower bound for the diagonal potential.
Its second moment then forces an impossible harmonic loss. -/
private theorem mass_le_zero {χ γ c C M : ℝ} {N : ℕ} {A B : ℕ → ℝ → ℝ}
    (hχ : 0 < χ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : ∀ n q, 0 < q → 0 ≤ A n q)
    (hB : ∀ n q, 0 < q → 0 ≤ B n q)
    (hanti : ∀ n q r, 0 < q → q ≤ r → A n r ≤ A n q)
    (hsq : ∀ n q v, 0 < q → 0 < v → v ≤ A n q → v ^ 2 ≤ B n q)
    (hupper : ∀ q, 0 < q → ∀ u, (∀ᶠ n in atTop, A n q ≤ u) → M ≤ u)
    (hstep : ∀ n ≥ N, ∀ q : ℝ, 0 < q → q * step χ n ≤ γ →
      A (n+1) q + c * q * step χ n ^ 2 * B n q ≤ A n q + C * Real.sqrt (step χ n) * step χ n) :
    M ≤ 0 := by
  let q (n : ℕ) := γ * (χ + n + 1)
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have hm : Monotone q := fun i j hij =>
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr hij)) le_rfl) hγ.le
  have he (n : ℕ) : q n * step χ n = γ := by
    unfold q step
    rw [mul_assoc, mul_one_div, div_self (by positivity), mul_one]
  have drop (n : ℕ) (hn : N ≤ n) (k : ℕ) (hk : k ≤ n) :
      A (n+1) (q k) + tail χ C (n+1) + c * q k * step χ n ^ 2 * B n (q k) ≤
        A n (q k) + tail χ C n := by
    have hu : q k * step χ n ≤ γ :=
      (mul_le_mul_of_nonneg_right (hm hk) (step_pos hχ n).le).trans_eq (he n)
    linarith only [hstep n hn (q k) (hq k) hu, tail_drop hχ hC n]
  let D (n : ℕ) := A n (q n) + tail χ C n
  have low (k : ℕ) (hk : N ≤ k) : M ≤ D k := by
    apply hupper (q k) (hq k)
    have hmono : AntitoneOn (fun n => A n (q k) + tail χ C n) {n | k ≤ n} := by
      apply antitoneOn_nat_Ici_of_succ_le
      intro n hn
      have hcost : 0 ≤ c * q k * step χ n ^ 2 * B n (q k) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc.le (hq k).le) (sq_nonneg _)) (hB _ _ (hq k))
      exact (le_add_of_nonneg_right hcost).trans (drop n (hk.trans hn) k hn)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (le_add_of_nonneg_right (tail_nonneg (χ := χ) hC n)).trans
      (hmono (show k ∈ {n | k ≤ n} from Nat.le_refl k) (show n ∈ {m | k ≤ m} from hn) hn)
  by_contra! hM
  let v := M / 2
  have hv : 0 < v := half_pos hM
  have hd : 0 < c * γ * v ^ 2 := by positivity
  apply no_drop (a := D) hχ hd (fun n => add_nonneg (hA _ _ (hq n)) (tail_nonneg hC n))
  filter_upwards [eventually_ge_atTop N, (tail_zero χ C).eventually_lt_const hv] with n hn ht
  have hl : v ≤ A n (q n) := by
    have hu := low n hn
    unfold D at hu
    unfold v at ht ⊢
    linarith only [hu, ht]
  have hcost : c * γ * v ^ 2 * step χ n ≤ c * q n * step χ n ^ 2 * B n (q n) := by
    calc
      _ = c * q n * step χ n ^ 2 * v ^ 2 := by rw [← he n]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsq n (q n) v (hq n) hv hl)
        (mul_nonneg (mul_nonneg hc.le (hq n).le) (sq_nonneg _))
  have hnext := hanti (n+1) (q n) (q (n+1)) (hq n) (hm (Nat.le_succ n))
  exact (add_le_add (add_le_add hnext le_rfl) hcost).trans (drop n hn n le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_test {W : Ω → ℝ × ℝ} (hW : Measurable W) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x => test q (W x)) P := by
  apply (integrable_const (1:ℝ)).mono'
    (((continuous_test hq.le).measurable.comp hW).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    rw [Function.comp_apply, Real.norm_of_nonneg (test_pos hq.le _).le]
    exact test_le_one hq.le _

private theorem square_bound {W : Ω → ℝ × ℝ} (hW : Measurable W) {s : Set Ω} {q v : ℝ}
    (hq : 0 < q) (hv : 0 < v) (h : v ≤ ∫ x in s, test q (W x) ∂P) :
    v ^ 2 ≤ ∫ x in s, test q (W x) ^ 2 ∂P := by
  have hi : Integrable (fun x => 2 * v * test q (W x)) (P.restrict s) :=
    ((integrable_test (P := P) hW hq).const_mul _).integrableOn
  have hi' : Integrable (fun x => test q (W x) ^ 2) (P.restrict s) := by
    apply (integrable_const (1:ℝ)).mono'
      ((((continuous_test hq.le).measurable.comp hW).pow_const 2).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_test_le_one hq.le _
  have hcmp : (∫ x in s, 2 * v * test q (W x) - v ^ 2 ∂P) ≤
      ∫ x in s, test q (W x) ^ 2 ∂P := by
    apply integral_mono (hi.sub (integrable_const _)) hi'
    intro x
    change 2 * v * test q (W x) - v ^ 2 ≤ test q (W x) ^ 2
    linarith only [sq_nonneg (test q (W x) - v)]
  rw [integral_sub hi (integrable_const _), integral_const_mul, setIntegral_const,
    smul_eq_mul] at hcmp
  have hm : P.real s ≤ 1 := measureReal_le_one
  linarith only [hcmp, mul_le_mul_of_nonneg_left h hv.le,
    mul_le_mul_of_nonneg_right hm (sq_nonneg v)]

/-- On the surviving, convergent event, any eventual upper bound for
the integral at a *fixed* scale bounds the probability of that event. -/
private theorem fixed_limit {W : ℕ → Ω → ℝ × ℝ} {S : ℕ → Set Ω} {E : Set Ω} {N : ℕ}
    (hW : ∀ n, Measurable (W n)) (hE : MeasurableSet E)
    (hs : ∀ x ∈ E, ∀ n ≥ N, x ∈ S n)
    (ht : ∀ x ∈ E, Tendsto (fun n => W n x) atTop (𝓝 0)) {q u : ℝ} (hq : 0 < q)
    (hu : ∀ᶠ n in atTop, (∫ x in S n, test q (W n x) ∂P) ≤ u) : P.real E ≤ u := by
  have hlim : Tendsto (fun n => ∫ x in E, test q (W n x) ∂P) atTop (𝓝 (P.real E)) := by
    have hc : ∀ᵐ x ∂P.restrict E, Tendsto (fun n => test q (W n x)) atTop (𝓝 1) := by
      filter_upwards [ae_restrict_mem hE] with x hx
      simpa only [test_zero, Function.comp_def] using
        (continuous_test hq.le).continuousAt.tendsto.comp (ht x hx)
    have h := tendsto_integral_of_dominated_convergence (μ := P.restrict E)
      (F := fun n x => test q (W n x)) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (fun n => ((continuous_test hq.le).measurable.comp (hW n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (test_pos hq.le _).le]
        exact test_le_one hq.le _) hc
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N, hu] with n hn hn'
  refine le_trans ?_ hn'
  exact setIntegral_mono_set (integrable_test (P := P) (hW n) hq).integrableOn
    (ae_of_all _ fun _ => (test_pos hq.le _).le) (ae_of_all _ fun x hx => hs x hx n hn)

end Limit

open Limit

/-- At each deterministic starting date the event of survival and convergence
to the origin is null. The sets may be arbitrary measurable sets. -/
theorem escape_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ} {S : ℕ → Set Ω} {N : ℕ} {χ γ c C : ℝ}
    (hχ : 0 < χ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C)
    (hW : ∀ n, Measurable (W n)) (hS : ∀ n, MeasurableSet (S n))
    (hstep : ∀ n ≥ N, ∀ q : ℝ, 0 < q → q * (1 / (χ + n + 1)) ≤ γ →
      (∫ x in S (n+1), test q (W (n+1) x) ∂P) +
      c * q * (1 / (χ + n + 1)) ^ 2 * (∫ x in S n, test q (W n x) ^ 2 ∂P) ≤
      (∫ x in S n, test q (W n x) ∂P) + C * Real.sqrt (1 / (χ + n + 1)) * (1 / (χ + n + 1))) :
    ∀ᵐ x ∂P, (∀ n ≥ N, x ∈ S n) → ¬ Tendsto (fun n => W n x) atTop (𝓝 0) := by
  let E := {x | (∀ n ≥ N, x ∈ S n) ∧ Tendsto (fun n => W n x) atTop (𝓝 0)}
  have hm : MeasurableSet E := by
    change MeasurableSet ({x | ∀ n ≥ N, x ∈ S n} ∩
      {x | Tendsto (fun n => W n x) atTop (𝓝 0)})
    refine MeasurableSet.inter ?_ (measurableSet_tendsto (𝓝 0) hW)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hS n
  let A (n : ℕ) (q : ℝ) := ∫ x in S n, test q (W n x) ∂P
  let B (n : ℕ) (q : ℝ) := ∫ x in S n, test q (W n x) ^ 2 ∂P
  have hp : P.real E ≤ 0 := by
    refine mass_le_zero (A := A) (B := B) (N := N) hχ hγ hc hC ?_ ?_ ?_ ?_ ?_ hstep
    · exact fun _ _ hq => integral_nonneg fun _ => (test_pos hq.le _).le
    · exact fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
    · intro n q r hq hqr
      exact integral_mono (integrable_test (P := P) (hW n) (hq.trans_le hqr)).integrableOn
        (integrable_test (P := P) (hW n) hq).integrableOn
        (fun _ => test_antitone hq.le hqr _)
    · exact fun n _ _ hq hv h => square_bound (hW n) hq hv h
    · exact fun _ hq _ hu => fixed_limit (S := S) (N := N) hW hm
        (fun _ hx => hx.1) (fun _ hx => hx.2) hq hu
  have h0 : P E = 0 := (measureReal_eq_zero_iff (measure_ne_top P E)).mp
    (le_antisymm hp measureReal_nonneg)
  rw [ae_iff]
  simpa only [not_imp, not_not] using h0

end CQL.Escape
