module

public import CQL.Equilibrium.Benchmark
public import CQL.Equilibrium.WeightedSpectrum
public import CQL.Equilibrium.RegularFibers

/-!
# Hyperbolicity at regular benchmarks

The two spectra are those of the normalized derivative and the true
joint simplex tangent. No conclusion about nonlinear attraction or
persistence under perturbation is needed for this implication.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Set MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem normalized_real (h : ConstantCompetitivePayoffs T) {z : ℂ}
    (hz : z ∈ complexCharacteristicRoots (normalizedJacobian T β v)) :
    z.im = 0 := by
  obtain ⟨b,hb⟩ := (benchmark_iff T).mp h
  rw [complexCharacteristicRoots,← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ S),
    LinearMap.toMatrix_eq_toMatrix',normalized_matrix T β v hb] at hz
  exact weighted_aroot_real _ (response_psd T β v) hz

theorem joint_real (h : ConstantCompetitivePayoffs T) {z : ℂ}
    (hz : z ∈ complexCharacteristicRoots (jointTangentJacobian T β v)) :
    z.im = 0 := by
  rw [jointTangentJacobian_complexRoots] at hz
  rcases Multiset.mem_add.mp hz with h' | h'
  · exact normalized_real T β v h h'
  · rw [Multiset.eq_of_mem_replicate h']
    norm_num

def BothHyperbolic : Prop :=
  HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
  HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v))

theorem regular_hyperbolic (h : ConstantCompetitivePayoffs T) (hr : RegularAt T β v) :
    BothHyperbolic T β v := by
  have hn : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) := by
    intro z hz hre
    have ez : z = 0 := Complex.ext hre (normalized_real T β v h hz)
    exact hr (zero_characteristic_det _ (ez ▸ hz))
  exact ⟨hn,(jointTangentJacobian_hyperbolicity_and_unstable_count T β v).1.mp hn⟩

def FiniteHyperbolic : Prop :=
  (sveSet T β).Finite ∧ ∀ w, IsSVE T β w → BothHyperbolic T β w

theorem finite_hyperbolic (h : ConstantCompetitivePayoffs T) (hr : Regular T β) :
    FiniteHyperbolic T β :=
  ⟨finite_of_regular T hr,fun w hw => regular_hyperbolic T β w h (hr w hw)⟩

variable (H : MenuSupport S)

theorem constant_tree (x : (constant H).Data) :
    ConstantCompetitivePayoffs ((constant H).tree x) :=
  (mem_constSpace H _).mp x.2.property

theorem fixed_benchmark (m : PositiveSimplex (Menu H)) :
    let P := constant H
    let G := {p : P.space | Regular (P.tree (m,p)) β ∧ FiniteHyperbolic (P.tree (m,p)) β}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  have step (p : (constant H).space) (hp : p ∈ (constant H).fixed m β) :
      Regular ((constant H).tree (m,p)) β ∧ FiniteHyperbolic ((constant H).tree (m,p)) β :=
    ⟨hp,finite_hyperbolic _ β (constant_tree H (m,p)) hp⟩
  refine ⟨mem_of_superset ((constant H).fixed_residual m β) (fun p => step p),?_⟩
  intro μ hμ
  exact ((constant H).fixed_ae m β μ).mono step

end CQL.Regularity
