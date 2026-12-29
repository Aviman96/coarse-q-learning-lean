module

public import CQL.ExponentialLearning.Coordinates
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Discrete observations with the count as sufficient statistic

The carrier masses allow a common proof for the bounded and unbounded count
models in §5.1, footnote 41. The point probabilities identify the *entire*
sampling measure and the partition integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace CQL.ExponentialLearning

/-- A candidate log partition function and family of count laws, verified by
their singleton masses. -/
structure Counts where
  mass : ℕ → ℝ
  cumulant : ℝ → ℝ
  distribution : ℝ → Measure ℕ
  nonneg : ∀ n, 0 ≤ mass n
  prob : ∀ θ, IsProbabilityMeasure (distribution θ)
  formula : ∀ θ n, distribution θ {n} =
    ENNReal.ofReal (exp (-cumulant θ) * exp (θ * n) * mass n)

namespace Counts

variable (C : Counts)

def carrier : Measure ℕ :=
  Measure.sum (fun n ↦ ENNReal.ofReal (C.mass n) • Measure.dirac n)

theorem density (θ : ℝ) :
    C.distribution θ = C.carrier.withDensity
      (fun n ↦ ENNReal.ofReal (exp (-C.cumulant θ) * exp (θ * n))) := by
  apply Measure.ext_of_singleton
  intro n
  rw [C.formula, withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
    carrier, Measure.sum_smul_dirac_singleton, ENNReal.ofReal_mul
      (mul_nonneg (exp_pos _).le (exp_pos _).le)]

theorem partition (θ : ℝ) :
    Integrable (fun n : ℕ ↦ exp (θ * n)) C.carrier ∧
    (∫ n, exp (θ * n) ∂C.carrier) = exp (C.cumulant θ) ∧
    C.carrier.tilted (fun n ↦ θ * n) = C.distribution θ := by
  have hp := C.prob θ
  rw [C.density] at hp
  obtain ⟨hi, hA, ht⟩ := normalized_tilt (f := fun n : ℕ ↦ θ * n) (.of_discrete)
    (exp_pos (-C.cumulant θ)) hp
  rw [exp_neg, inv_inv] at hA
  exact ⟨hi, hA, ht.trans (C.density θ).symm⟩

private theorem finite_domain :
    integrableExpSet (fun n : ℕ ↦ (n : ℝ)) C.carrier = univ :=
  eq_univ_of_forall (fun t ↦ (C.partition t).1)

/-- The normalized sampling laws determine a regular family. -/
def family : Family ℕ where
  carrier := C.carrier
  stat n := n
  measurable := .of_discrete
  nonzero := by
    intro h
    have e := (C.partition 0).2.1
    rw [h, integral_zero_measure] at e
    exact (exp_pos _).ne e
  regular := by rw [C.finite_domain]; exact isOpen_univ
  inhabited := by rw [C.finite_domain]; exact univ_nonempty

theorem domain : C.family.domain = univ := C.finite_domain

theorem A_eq : C.family.A = C.cumulant := by
  funext θ
  change log (∫ n, exp (θ * n) ∂C.carrier) = C.cumulant θ
  rw [(C.partition θ).2.1, log_exp]

theorem law_eq (θ : ℝ) : C.family.law θ = C.distribution θ := (C.partition θ).2.2

/-- The probability of an actual count is the carrier factor times the relative likelihood. -/
theorem point_probability (θ : ℝ) (n : ℕ) :
    (C.family.law θ).real {n} = C.mass n * C.family.likelihood n θ := by
  rw [C.law_eq, measureReal_def, C.formula, ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (C.nonneg _)),
    Family.likelihood, C.A_eq, sub_eq_neg_add, exp_add, mul_comm (C.mass n)]
  rfl

/-- A finite history of counts is compatible when every observed count has
positive carrier mass. This is equivalent to positive likelihood for every θ. -/
def compatible {ι : Type*} (s : Finset ι) (x : ι → ℕ) : Prop :=
  ∀ j ∈ s, 0 < C.mass (x j)

def factor {ι : Type*} (s : Finset ι) (x : ι → ℕ) : ℝ :=
  ∏ j ∈ s, C.mass (x j)

theorem factor_pos {ι : Type*} {s : Finset ι} {x : ι → ℕ} (h : C.compatible s x) :
    0 < C.factor s x := Finset.prod_pos h

theorem evidence_eq {ι : Type*} (s : Finset ι) (x : ι → ℕ) (θ : ℝ) :
    C.family.evidence s x (C.factor s x) θ =
      ∏ j ∈ s, (C.family.law θ).real {x j} := by
  simp only [Family.evidence, factor, point_probability, Finset.prod_mul_distrib]

/-- With compatible counts and the two identified conjugate densities, the
posterior includes the whole product of point probabilities. In particular
the updated law is proper and the sampling mean is posterior integrable. -/
theorem update {ι : Type*} {s : Finset ι} {x : ι → ℕ} (h : C.compatible s x)
    {w z w' z' : ℝ} (hw : 0 < w) (hp : C.family.Proper w z)
    (hu : C.family.Proper w' z') (hw' : w + s.card = w')
    (hz' : C.family.center w z s x = z') {φ : ℝ → ℝ} {ν : Measure ℝ}
    (hmap : (C.family.dy w' z').map φ = ν) :
    let post := C.family.posterior w z s x (C.factor s x)
    IsProbabilityMeasure post ∧ post.map φ = ν ∧ Integrable C.family.mean post ∧
      (∫ t, C.family.mean t ∂post) = z' := by
  have he := C.family.conjugacy hw hp s x (C.factor_pos h)
  rw [hw', hz'] at he
  have hpos : 0 < w' := hw' ▸ add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg _)
  dsimp only
  rw [he]
  exact ⟨C.family.dy_probability hu, hmap, C.family.dy_mean hpos hu⟩

end Counts
end CQL.ExponentialLearning
