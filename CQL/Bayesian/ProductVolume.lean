module

public import CQL.Bayesian.RowThickness
public import CQL.Bayesian.DirichletProduct
public import CQL.Bayesian.Concentration
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform product-prior thickness in the parameter sup norm

The sum of the row exponents is exactly the exponent stated in
Appendix H. The class constants are multiplied before choosing the
center and radius.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set

variable {S Y : Type*} [Fintype S] [Fintype Y]

def exponent (a : S → Y → ℝ) :=
  (Fintype.card S : ℝ) * ((Fintype.card Y : ℝ) - 1) +
    ∑ i, ∑ j, max (a i j - 1) 0

theorem exponent_eq (a : S → Y → ℝ) :
    exponent a = ∑ i, degree (a i) Finset.univ := by
  simp [exponent,degree,excess,Finset.sum_add_distrib,nsmul_eq_mul]
  ring

omit [Fintype S] in
theorem near_pi (q : S → Law Y) (r : ℝ) :
    near q r = Set.pi univ (fun i => region Finset.univ (q i).mass r) := by
  ext x
  simp [near,region,Set.mem_pi]

theorem product_thickness [DecidableEq Y] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}
    (ha : PositiveShapes a) (hp : ProductPrior a P) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : S → Law Y, ∀ r : ℝ, 0 < r → r ≤ 1 →
      C * r ^ exponent a ≤ P.real (near q r) := by
  obtain ⟨μ,hμ,rfl⟩ := hp
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).probability (ha i)
  choose c hc h using fun i => row_thickness (ha i) (hμ i)
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ => hc i, ?_⟩
  intro q r hr hr'
  rw [near_pi,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod, exponent_eq,
    Real.rpow_sum_of_pos hr,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hc i).le (by positivity)) ?_
  intro i _
  exact h i (q i).mass ⟨fun j _ => (q i).nonneg j,(q i).total⟩ r hr hr'

end CQL.Bayesian.Thickness
