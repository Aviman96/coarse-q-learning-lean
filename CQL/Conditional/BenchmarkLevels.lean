module

public import CQL.Conditional.ExceptionalLevels
public import CQL.Equilibrium.BenchmarkSpectrum

/-!
# Q-001, hyperbolicity outside finitely many levels

This file concerns the owner-approved auxiliary assertion. It gives
the fixed-tree exceptional set simultaneously for the normalized and
joint equations. It does not assert convergence at exceptional levels.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open Regularity Set MeasureTheory Filter
universe u
variable {S : Type u} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def CofiniteHyperbolicity : Prop :=
  ∃ B : Set ℝ, B.Finite ∧ B ⊆ Ioi 0 ∧
    ∀ β : Sensitivity, (β : ℝ) ∉ B → Regular T β ∧ FiniteHyperbolic T β

theorem cofinite_hyperbolic (h : ConstantCompetitivePayoffs T) (X04 : RealExpProjectionInput.{u})
    (hr : RationalRegular T) : CofiniteHyperbolicity T := by
  obtain ⟨B,hf,hp,hB⟩ := cofinite_regular T X04 hr
  exact ⟨B,hf,hp,fun β hb => ⟨(hB β hb).1,finite_hyperbolic T β h (hB β hb).1⟩⟩

variable (H : MenuSupport S)

theorem generic_benchmark_levels (X04 : RealExpProjectionInput.{u}) :
    (constant H).Generic {x | CofiniteHyperbolicity ((constant H).tree x)} := by
  have sub : {x | RationalRegular ((constant H).tree x)} ⊆
      {x | CofiniteHyperbolicity ((constant H).tree x)} :=
    fun x => cofinite_hyperbolic _ (constant_tree H x) X04
  refine ⟨mem_of_superset (generic_rational (constant H)).1 sub,?_⟩
  intro base μ hμ
  exact measure_mono_null (Set.image_mono (compl_subset_compl.mpr sub))
    ((generic_rational (constant H)).2 base μ)

theorem fixed_benchmark_levels (m : PositiveSimplex (Menu H))
    (X04 : RealExpProjectionInput.{u}) :
    let P := constant H
    let G := {p : P.space | CofiniteHyperbolicity (P.tree (m,p))}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  obtain ⟨hc,hm⟩ := generic_fixed_rational (constant H) m
  have step (p : (constant H).space) := cofinite_hyperbolic _ (constant_tree H (m,p)) X04
  refine ⟨mem_of_superset hc (fun p => step p),?_⟩
  intro μ hμ
  exact (hm μ).mono step

end CQL.Conditional
