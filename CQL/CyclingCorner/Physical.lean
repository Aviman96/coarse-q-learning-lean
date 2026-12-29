module

public import CQL.CyclingCorner.Figure
public import CQL.Examples.CycleAttainmentTable
public import CQL.Examples.CyclingJointSpectrum
import Mathlib.Tactic.Linarith

/-! # The physical rows and the exact centered cutoff -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


open Objective Attainment Probability

theorem physical_table (u : ℝ) (K : WithinClassKernel Objective.classOf) :
    let D := problem (table u) K
    D.classOf = ![0,1,1,2,2] ∧ D.mean = ![u,1,-1,3/2,-3/4] ∧
    D.mass = physicalMass ∧
    (∀ p, 0 < D.mass p ↔ p = physicalAB ∨ p = physicalBC ∨ p = physicalC) ∧
    (∀ p, 0 < D.mass p →
      physicalMean K D.mean p = payoff0 (table u).tree (p.val.image Objective.classOf)) ∧
    TableRelabel D.reducedTree (table u).tree (labels (table u) K) ∧
    Fintype.card D.ActiveClass = 3 ∧ D.availableAlternatives.card = 5 ∧
      D.reducedTree.support.menus.card = 3 := by
  refine ⟨rfl,?_,rfl,positive_rows _ _,row_means _ _,reduction _ _,counts _ _⟩
  change means (table u) = _
  obtain ⟨_,_,_,hu,hv,hw,hz,ht⟩ := primitives u
  rw [means,hu,hv,hw,hz,ht]

open Polynomial

theorem centered_normalized (β : Sensitivity) :
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift baseTree β) 0).toLinearMap =
      {positiveRoot β,negativeRoot β} + {-1} := by
  have hx : (X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1:ℝ)
  have hr : (X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def,Polynomial.map_add,map_X,Polynomial.map_one,← C_1,roots_X_add_C]
  rw [fderiv_normalizedDrift_eq_normalizedJacobian,complexCharacteristicRoots,
    normalized_center_charpoly,
    aroots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero hx),hr]
  rw [← complexCharacteristicRoots,planar_roots]

theorem centered_case (β : Sensitivity) :
    (∀ V, IsSVE (table 0).tree β V ↔ V = 0) ∧
    propensity (table 0).tree β 0 = ![1/6,1/3,1/2] ∧
    ((8:ℝ) < β →
      FullCycle (table 0) β 0 ∧ 0 < (positiveRoot β).re ∧
      positiveRoot β ∈ complexCharacteristicRoots
        (fderiv ℝ (normalizedDrift (table 0).tree β) 0).toLinearMap ∧
      positiveRoot β ∈ complexCharacteristicRoots
        (fderiv ℝ (relativeJointDrift (table 0).tree β
          (0,propensity (table 0).tree β 0)) 0).toLinearMap) := by
  rw [centered,centeredTable_tree]
  refine ⟨(base_equilibrium β).1,(base_equilibrium β).2,?_⟩
  intro hb
  refine ⟨(centered_full_cycle _ hb).2,?_,?_⟩
  · rw [(root_real_parts β).1]
    linarith
  rw [centered_normalized,show propensity baseTree β 0 = frequencies from (base_equilibrium β).2,
    relative_joint_roots]
  simp [Multiset.insert_eq_cons]

end Figure
end CQL.Cycling.Robust
