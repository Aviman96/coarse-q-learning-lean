module

public import CQL.Bayesian.ProductBias
public import CQL.Bayesian.Simplex

/-!
# Product priors and conjugacy for a selected class

The prior is a probability distribution on real arrays supported on
the product of simplices. Nothing depends on the order used to build
each finite Dirichlet measure. A realized reward tilts one coordinate.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal

variable {S Y : Type*} [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]

def PositiveShapes (a : S → Y → ℝ) : Prop := ∀ i j, 0 < a i j

def ProductPrior (a : S → Y → ℝ) (P : Measure (S → Y → ℝ)) : Prop :=
  ∃ μ : S → Measure (Y → ℝ), (∀ i, Dirichlet (a i) Finset.univ (μ i)) ∧ P = Measure.pi μ

def observe (a : S → Y → ℝ) (i : S) (j : Y) (k : S) : Y → ℝ :=
  if k = i then raiseShape (a i) j else a k

def shapeMass (a : S → Y → ℝ) (i : S) := massOn (a i) Finset.univ

def predictive (a : S → Y → ℝ) (i : S) (j : Y) := a i j / shapeMass a i

variable {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

omit [Fintype S] [Fintype Y] in
theorem PositiveShapes.observe (ha : PositiveShapes a) (i : S) (j : Y) :
    PositiveShapes (Bayesian.observe a i j) := by
  intro k y
  unfold Bayesian.observe
  split
  · exact raise_pos (ha i) j y
  · exact ha k y

omit [DecidableEq S] [DecidableEq Y] [Fintype S] in
theorem PositiveShapes.mass [Nonempty Y] (ha : PositiveShapes a) (i : S) :
    0 < shapeMass a i := mass_pos (ha i) Finset.univ_nonempty

omit [DecidableEq S] [DecidableEq Y] [Fintype S] in
theorem PositiveShapes.predictive (ha : PositiveShapes a) (i : S) (j : Y) :
    0 < Bayesian.predictive a i j := by
  let _ : Nonempty Y := ⟨j⟩
  exact div_pos (ha i j) (ha.mass i)

omit [DecidableEq S] in
theorem ProductPrior.exists_prior [Nonempty Y] (a : S → Y → ℝ) :
    ∃ P, ProductPrior a P := by
  choose μ h using fun i => Dirichlet.exists_law (a i) Finset.univ_nonempty
  exact ⟨_,μ,h,rfl⟩

omit [DecidableEq S] in
theorem ProductPrior.probability (h : ProductPrior a P) (ha : PositiveShapes a) :
    IsProbabilityMeasure P := by
  obtain ⟨μ,hμ,rfl⟩ := h
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).probability (ha i)
  infer_instance

omit [DecidableEq S] in
theorem ProductPrior.interior (h : ProductPrior a P) (ha : PositiveShapes a) :
    ∀ᵐ q ∂P, ∀ i, InteriorOn Finset.univ (q i) := by
  obtain ⟨μ,hμ,rfl⟩ := h
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).probability (ha i)
  exact eventually_all.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval μ i).ae ((hμ i).interior (ha i))

theorem ProductPrior.update (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) :
    ∃ Q, ProductPrior (observe a i j) Q ∧
      ∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        ∫⁻ q, ENNReal.ofReal (q i j) * f q ∂P =
          ENNReal.ofReal (predictive a i j) * ∫⁻ q, f q ∂Q := by
  obtain ⟨μ,hμ,rfl⟩ := h
  obtain ⟨ρ,hρ,ht⟩ := (hμ i).update (ha i) (Finset.mem_univ j)
  let ν := fun k => if k = i then ρ else μ k
  have hν (k : S) : Dirichlet (observe a i j k) Finset.univ (ν k) := by
    by_cases hk : k = i
    · simpa [hk,observe,ν] using hρ
    · simpa only [observe,ν,ite_eq_right hk] using hμ k
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).probability (ha i)
  let _ : ∀ k, IsProbabilityMeasure (ν k) :=
    fun k => (hν k).probability (ha.observe i j k)
  have he : Tilt j (predictive a i j) (μ i) (ν i) := by
    simpa [ν,predictive,shapeMass] using ht
  refine ⟨_,⟨ν,hν,rfl⟩,fun f hf => ?_⟩
  exact product_tilt (ha.predictive i j) he (fun k hk => (ite_eq_right hk).symm) hf

theorem ProductPrior.mean (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) :
    ∫⁻ q, ENNReal.ofReal (q i j) ∂P = ENNReal.ofReal (predictive a i j) := by
  obtain ⟨Q,hQ,ht⟩ := h.update ha i j
  let _ := hQ.probability (ha.observe i j)
  simpa using ht (fun _ => 1) measurable_const

theorem ProductPrior.second (h : ProductPrior a P) (ha : PositiveShapes a) (i : S) (j : Y) :
    ∫⁻ q, ENNReal.ofReal (q i j) * ENNReal.ofReal (q i j) ∂P =
      ENNReal.ofReal (predictive a i j) *
        ENNReal.ofReal ((a i j + 1)/(shapeMass a i + 1)) := by
  obtain ⟨Q,hQ,ht⟩ := h.update ha i j
  have hm : Measurable (fun q : S → Y → ℝ => ENNReal.ofReal (q i j)) :=
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [ht _ hm, hQ.mean (ha.observe i j)]
  have he : predictive (observe a i j) i j = (a i j + 1)/(shapeMass a i + 1) := by
    rw [predictive,shapeMass,shapeMass,show observe a i j i = raiseShape (a i) j from ite_eq_left rfl,
      mass_raise _ (Finset.mem_univ j)]
    simp [raiseShape]
  rw [he]

end CQL.Bayesian
