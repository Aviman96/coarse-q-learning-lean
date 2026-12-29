module

public import CQL.Dynamics.CompetitiveConvergence

/-!
# Simultaneous convergence for a prescribed countable set of levels

A generic benchmark has regular, finite hyperbolic fibers and both flows
converge at every level of the list. The set may be chosen at fixed menu
probabilities or in the full parameter chart. No assertion here exchanges
a countable family with all real sensitivities.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def regularConclusion (β : Sensitivity) : Prop :=
  Regular T β ∧ FiniteHyperbolic T β ∧ PointConvergent T β

theorem at_regular (h : ConstantCompetitivePayoffs T) {β : Sensitivity} (hr : Regular T β) :
    regularConclusion T β :=
  ⟨hr, finite_hyperbolic T β h hr, regular_convergent h hr⟩

theorem outside_regular_exceptions (h : ConstantCompetitivePayoffs T) {B : Set ℝ}
    (hr : ∀ β : Sensitivity, (β : ℝ) ∉ B → Regular T β) :
    ∀ β : Sensitivity, (β : ℝ) ∉ B → regularConclusion T β :=
  fun β he => at_regular T h (hr β he)

variable (H : MenuSupport S) {I : Type*} [Countable I] (β : I → Sensitivity)

theorem generic_list :
    (constant H).Generic {x | ∀ i, regularConclusion ((constant H).tree x) (β i)} := by
  let P := constant H
  have sub : {x | ∀ i, Regular (P.tree x) (β i)} ⊆
      {x | ∀ i, regularConclusion (P.tree x) (β i)} :=
    fun x hx i => at_regular _ (constant_tree H x) (hx i)
  refine ⟨mem_of_superset (P.generic_countable β).1 sub,?_⟩
  intro base μ hμ
  exact measure_mono_null (Set.image_mono (compl_subset_compl.mpr sub))
    ((P.generic_countable β).2 base μ)

theorem generic_list_fixed (m : PositiveSimplex (Menu H)) :
    let P := constant H
    let G := {p : P.space | ∀ i, regularConclusion (P.tree (m,p)) (β i)}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  let P := constant H
  constructor
  · change ∀ᶠ p in residual P.space, ∀ i, regularConclusion (P.tree (m,p)) (β i)
    exact eventually_countable_forall.mpr fun i => mem_of_superset (P.fixed_residual m (β i))
      (fun p hp => at_regular _ (constant_tree H (m,p)) hp)
  · intro μ hμ
    change ∀ᵐ p ∂μ, ∀ i, regularConclusion (P.tree (m,p)) (β i)
    exact ae_all_iff.mpr fun i => (P.fixed_ae m (β i) μ).mono
      fun p hp => at_regular _ (constant_tree H (m,p)) hp

end CQL.Competitive
