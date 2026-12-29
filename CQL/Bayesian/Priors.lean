module

public import CQL.Bayesian.Beliefs
public import CQL.Bayesian.Bracketing
public import CQL.Bayesian.Recommendations

/-!
# Realized likelihoods with menus and signals

An arbitrary feasible record includes its actual menu, choice, base
outcome and the optional signal. A one-element signal space gives the
unperturbed model. The law of menus and signals is factored explicitly.
An action prescribed by the policy contributes no additional probability.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory
open scoped ENNReal

variable {S Y I : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [Fintype I]
    {T : ReducedTree S}

abbrev Observation (T : ReducedTree S) (Y I : Type*) := I × Incidence T.support × Y

namespace Model
variable (D : Model T Y) (p : PositiveSimplex I)

def chosen (o : Observation T Y I) : S × Y := (o.2.1.2.val,o.2.2)

def fixedWeight (o : Observation T Y I) : ℝ :=
  p.val o.1 * D.subjective.val o.2.1.1

theorem fixedWeight_pos (o : Observation T Y I) : 0 < D.fixedWeight p o :=
  mul_pos (p.property.1 _) (D.subjective.property.1 _)

def prefixWeight (l : List (Observation T Y I)) : ℝ :=
  (l.map (D.fixedWeight p)).prod

theorem prefixWeight_pos (l : List (Observation T Y I)) : 0 < D.prefixWeight p l := by
  induction l with
  | nil => exact one_pos
  | cons o r ih => exact mul_pos (D.fixedWeight_pos p o) ih

def dataLikelihood (l : List (Observation T Y I)) (q : S → Y → ℝ) : ℝ≥0∞ :=
  (l.map (fun o => ENNReal.ofReal (D.fixedWeight p o * q (chosen o).1 (chosen o).2))).prod

theorem likelihood_split (l : List (Observation T Y I)) (q : S → Y → ℝ) :
    D.dataLikelihood p l q = ENNReal.ofReal (D.prefixWeight p l) * likelihood (l.map chosen) q := by
  induction l with
  | nil => simp [dataLikelihood,prefixWeight,likelihood]
  | cons o r ih =>
    change ENNReal.ofReal (D.fixedWeight p o * q (chosen o).1 (chosen o).2) *
      D.dataLikelihood p r q = _
    rw [ih,List.map_cons,likelihood,
      show D.prefixWeight p (o::r) = D.fixedWeight p o * D.prefixWeight p r from rfl,
      ENNReal.ofReal_mul (D.fixedWeight_pos p o).le,
      ENNReal.ofReal_mul (D.fixedWeight_pos p o).le]
    dsimp only
    ac_rfl

variable [DecidableEq Y] [Nonempty Y] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

theorem exact_posterior (ha : PositiveShapes a) (h : ProductPrior a P)
    (l : List (Observation T Y I)) :
    let r := l.map chosen
    ∃ Q, ProductPrior (post a r) Q ∧
      (∀ i j, post a r i j = a i j + (r.count (i,j) : ℝ)) ∧
      (0 < ∫⁻ q, D.dataLikelihood p l q ∂P) ∧
      (∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ q, D.dataLikelihood p l q * f q ∂P) /
          (∫⁻ q, D.dataLikelihood p l q ∂P) = ∫⁻ q, f q ∂Q) ∧
      ∀ i, (∫ q, weighted D.reward q i ∂Q) =
        (shapeMass a i * prediction D.reward a i + earnings D.reward i r) /
          (shapeMass a i + visits i r) := by
  simp only [likelihood_split]
  exact h.posterior ha D.reward _ (D.prefixWeight_pos p l)

def forecast (a : S → Y → ℝ) (ha : PositiveShapes a) (i : S) : Law Y :=
  ⟨predictive a i,fun j => (ha.predictive i j).le,predictive_total ha i⟩

omit [DecidableEq Y] in
theorem forecast_value (ha : PositiveShapes a) :
    D.beliefsValue (forecast a ha) = prediction D.reward a := by
  funext i
  simp only [beliefsValue,forecast,predictive,prediction,weighted,Finset.sum_div,mul_div_assoc]

theorem posterior_optimal (ha : PositiveShapes a) (h : ProductPrior a P) (φ : Selector T.support) :
    D.Optimal (forecast a ha) φ ↔ ∀ ω, Maximizes T.support
      (fun i => ∫ q, weighted D.reward q i ∂P) ω (φ ω).val := by
  have hw : (fun i => ∫ q, weighted D.reward q i ∂P) = prediction D.reward a :=
    funext (h.expected ha D.reward)
  rw [hw,D.optimal_iff,forecast_value]

theorem separate_bonus (ha : PositiveShapes a) (h : ProductPrior a P)
    (τ : ℝ) (φ : Selector T.support) (ω : Menu T.support) (i : S) :
    D.payoff (forecast a ha) τ φ ω i =
      (∫ q, weighted D.reward q i ∂P) + bonus τ φ ω i := by
  rw [payoff,forecast_value,h.expected ha]

end Model
end CQL.Bayesian
