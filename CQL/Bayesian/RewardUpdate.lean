module

public import CQL.Bayesian.Products
public import CQL.Bayesian.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The posterior reward along an arbitrary finite history

Observations are pairs of the class actually selected and its base reward.
The alphabet can also contain hypothetical outcomes of zero objective mass.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory
open scoped ENNReal

variable {S Y : Type*} [DecidableEq S] [DecidableEq Y]

def visits (i : S) : List (S × Y) → ℕ
  | [] => 0
  | (k,_) :: r => (if k = i then 1 else 0) + visits i r

def earnings (v : Y → ℝ) (i : S) : List (S × Y) → ℝ
  | [] => 0
  | (k,j) :: r => (if k = i then v j else 0) + earnings v i r

variable [Fintype Y]

def weighted (v : Y → ℝ) (a : S → Y → ℝ) (i : S) := ∑ j, v j * a i j

def prediction (v : Y → ℝ) (a : S → Y → ℝ) (i : S) :=
  weighted v a i / shapeMass a i

theorem weighted_raise (v : Y → ℝ) (a : S → Y → ℝ) (i : S) (j : Y) :
    weighted v (observe a i j) i = weighted v a i + v j := by
  simp [weighted,observe,raiseShape,mul_add,Finset.sum_add_distrib]

theorem post_statistics (v : Y → ℝ) (l : List (S × Y)) (a : S → Y → ℝ) (i : S) :
    shapeMass (post a l) i = shapeMass a i + visits i l ∧
    weighted v (post a l) i = weighted v a i + earnings v i l := by
  induction l generalizing a with
  | nil => simp [post,visits,earnings]
  | cons p r ih =>
    obtain ⟨k,j⟩ := p
    rw [post,(ih _).1,(ih _).2,visits,earnings,Nat.cast_add]
    by_cases hk : k = i
    · subst k
      rw [weighted_raise]
      simp only [shapeMass,observe,ite_true,mass_raise _ (Finset.mem_univ _),
        Nat.cast_one,add_assoc,and_self]
    · simp [shapeMass,weighted,observe,hk,Ne.symm hk]

theorem harmonic [Nonempty Y] (v : Y → ℝ) (l : List (S × Y)) {a : S → Y → ℝ}
    (ha : PositiveShapes a) (i : S) :
    prediction v (post a l) i =
      (shapeMass a i * prediction v a i + earnings v i l) /
        (shapeMass a i + visits i l) := by
  obtain ⟨hm,hw⟩ := post_statistics v l a i
  rw [prediction,prediction,hw,hm,mul_div_cancel₀ _ (ha.mass i).ne']

variable [Fintype S] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

theorem ProductPrior.expected (h : ProductPrior a P) (ha : PositiveShapes a)
    (v : Y → ℝ) (i : S) :
    (∫ q, weighted v q i ∂P) = prediction v a i := by
  unfold weighted prediction
  rw [integral_finsetSum _ (fun j _ => (h.coord_integrable ha i j).1.const_mul (v j))]
  unfold weighted
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,h.real_mean ha,predictive,mul_div_assoc]

theorem ProductPrior.posterior [Nonempty Y] (h : ProductPrior a P) (ha : PositiveShapes a)
    (v : Y → ℝ) (l : List (S × Y)) {c : ℝ} (hc : 0 < c) :
    ∃ Q, ProductPrior (post a l) Q ∧
      (∀ i j, post a l i j = a i j + (l.count (i,j) : ℝ)) ∧
      (0 < ∫⁻ q, ENNReal.ofReal c * likelihood l q ∂P) ∧
      (∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ q, ENNReal.ofReal c * likelihood l q * f q ∂P) /
          (∫⁻ q, ENNReal.ofReal c * likelihood l q ∂P) = ∫⁻ q, f q ∂Q) ∧
      ∀ i, (∫ q, weighted v q i ∂Q) =
        (shapeMass a i * prediction v a i + earnings v i l) /
          (shapeMass a i + visits i l) := by
  obtain ⟨Q,hQ,hc',hf⟩ := h.normalized ha l hc
  refine ⟨Q,hQ,post_shape l a,?_,hf,fun i => ?_⟩
  · rw [hc']
    exact ENNReal.ofReal_pos.mpr (mul_pos hc (evidence_pos ha l))
  · rw [hQ.expected (ha.post l),harmonic v l ha]

end CQL.Bayesian
