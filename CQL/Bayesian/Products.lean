module

public import CQL.Bayesian.DirichletProduct
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.List.Count

/-!
# Exact updating on every realized history

Each list records the chosen class and base reward in chronological
order. The policy need not be stationary. For a fixed realized history
only those coordinates enter its likelihood. Factors independent of
the unknown parameter can be removed after normalization.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory
open scoped ENNReal

variable {S Y : Type*} [DecidableEq S] [DecidableEq Y]

def post (a : S → Y → ℝ) : List (S × Y) → S → Y → ℝ
  | [] => a
  | (i,j) :: r => post (observe a i j) r

def likelihood : List (S × Y) → (S → Y → ℝ) → ℝ≥0∞
  | [] => fun _ => 1
  | (i,j) :: r => fun q => ENNReal.ofReal (q i j) * likelihood r q

theorem post_shape (h : List (S × Y)) (a : S → Y → ℝ) (i : S) (j : Y) :
    post a h i j = a i j + (h.count (i,j) : ℝ) := by
  induction h generalizing a with
  | nil => simp [post]
  | cons p r ih =>
    obtain ⟨k,y⟩ := p
    rw [post,ih,List.count_cons]
    by_cases hi : k = i
    · subst k
      by_cases hj : y = j
      · subst y
        simp [observe,raiseShape,add_comm,add_assoc]
      · simp [observe,raiseShape,hj,Ne.symm hj]
    · simp [observe,hi,Ne.symm hi]

theorem PositiveShapes.post {a : S → Y → ℝ} (ha : PositiveShapes a) (h : List (S × Y)) :
    PositiveShapes (Bayesian.post a h) := by
  intro i j
  rw [post_shape]
  exact add_pos_of_pos_of_nonneg (ha i j) (Nat.cast_nonneg _)

omit [DecidableEq S] [DecidableEq Y] in
theorem likelihood_measurable (h : List (S × Y)) : Measurable (likelihood h) := by
  induction h with
  | nil => exact measurable_const
  | cons p r ih =>
    obtain ⟨i,j⟩ := p
    exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).ennreal_ofReal).mul ih

variable [Fintype S] [Fintype Y]

def evidence (a : S → Y → ℝ) : List (S × Y) → ℝ
  | [] => 1
  | (i,j) :: r => predictive a i j * evidence (observe a i j) r

variable {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

omit [Fintype S] in
theorem evidence_pos (ha : PositiveShapes a) (h : List (S × Y)) : 0 < evidence a h := by
  induction h generalizing a with
  | nil => exact one_pos
  | cons p r ih =>
    obtain ⟨i,j⟩ := p
    exact mul_pos (ha.predictive i j) (ih (ha.observe i j))

theorem ProductPrior.history (h : ProductPrior a P) (ha : PositiveShapes a) (l : List (S × Y)) :
    ∃ Q, ProductPrior (post a l) Q ∧
      ∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        ∫⁻ q, likelihood l q * f q ∂P =
          ENNReal.ofReal (evidence a l) * ∫⁻ q, f q ∂Q := by
  induction l generalizing a P with
  | nil => exact ⟨P,h,by intro f _; simp [likelihood,evidence]⟩
  | cons p r ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨R,hR,ht⟩ := h.update ha i j
    obtain ⟨Q,hQ,hq⟩ := ih hR (ha.observe i j)
    refine ⟨Q,hQ,fun f hf => ?_⟩
    simp only [likelihood,evidence,ENNReal.ofReal_mul (ha.predictive i j).le,mul_assoc]
    rw [ht (fun q => likelihood r q * f q) ((likelihood_measurable r).mul hf),hq _ hf]

theorem ProductPrior.normalized (h : ProductPrior a P) (ha : PositiveShapes a) (l : List (S × Y))
    {c : ℝ} (hc : 0 < c) :
    ∃ Q, ProductPrior (post a l) Q ∧
      (∫⁻ q, ENNReal.ofReal c * likelihood l q ∂P) = ENNReal.ofReal (c * evidence a l) ∧
      ∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ q, ENNReal.ofReal c * likelihood l q * f q ∂P) /
          (∫⁻ q, ENNReal.ofReal c * likelihood l q ∂P) = ∫⁻ q, f q ∂Q := by
  obtain ⟨Q,hQ,hq⟩ := h.history ha l
  let _ := hQ.probability (ha.post l)
  have he : ∫⁻ q, likelihood l q ∂P = ENNReal.ofReal (evidence a l) := by
    simpa using hq (fun _ => 1) measurable_const
  have hc' : (∫⁻ q, ENNReal.ofReal c * likelihood l q ∂P) = ENNReal.ofReal (c * evidence a l) := by
    rw [lintegral_const_mul _ (likelihood_measurable l), he, ENNReal.ofReal_mul hc.le]
  refine ⟨Q,hQ,hc',fun f hf => ?_⟩
  simp only [mul_assoc]
  have hm : Measurable (fun q => likelihood l q * f q) := (likelihood_measurable l).mul hf
  rw [lintegral_const_mul _ hm,hq _ hf, hc',← mul_assoc,
    ← ENNReal.ofReal_mul hc.le,mul_comm,ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.mpr (mul_pos hc (evidence_pos ha l))).ne' ENNReal.ofReal_ne_top]

end CQL.Bayesian
