module

public import CQL.MenuScores.Calibration
public import CQL.MenuScores.Kernel

/-!
# Physical menu and implementation weights

The primitive kernel first uses the original menu mass, then the logit
at the observed class menu, the fixed implementation rule and finally
the law of the selected arm. No reduction of payoffs to deterministic
means is made. The incidence carries exactly the menu and the class.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace CQL.MenuScores
open Probability

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  (D : ObjectiveModel A S) (R : RewardLaws A)

/-- Unnormalized mass of responses for the menu of `i` and the indicated
implementation. It includes every physical menu in the original fiber. -/
def fiberLaw (i : Incidence D.reducedTree.support) : Measure ℝ :=
  ∑ p : PhysicalMenu A with p.val.image D.classOf = D.originalMenu i.1.val,
    ENNReal.ofReal (D.mass p) •
      ∑ a ∈ representatives D.classOf p i.2.val.val,
        ENNReal.ofReal (D.implementation.weight p i.2.val.val a) • R.law a

theorem physical_mass (w : Menu D.reducedTree.support) :
    D.reducedTree.parameters.mass w = rawMenuMass D (D.originalMenu w.val) :=
  D.fiberMass_eq_original _

theorem fiberLaw_eq (i : Incidence D.reducedTree.support) :
    fiberLaw D R i =
      ENNReal.ofReal (D.reducedTree.parameters.mass i.1) • (conditionalRewards D R).law i := by
  ext U
  rw [physical_mass]
  simp only [fiberLaw,conditionalRewards,sum_apply,smul_apply,smul_eq_mul,rawMenuMass_mul_mixture]

variable [MeasurableSpace (Incidence D.reducedTree.support)]

/-- Joint law written with the original physical masses. The outer sum
groups physical menus by the class menu that the agent actually sees. -/
def cellPeriod (β : Sensitivity) (v : Valuation (Incidence D.reducedTree.support)) :
    Measure (Observation (Incidence D.reducedTree.support)) :=
  ∑ w : Menu D.reducedTree.support, ∑ s ∈ w.val.attach,
    ENNReal.ofReal (logit β (row D.reducedTree v w) w.val s.val) •
      (fiberLaw D R ⟨w,s⟩).map
        (fun r => ((cell w).val,(⟨w,s⟩ : Incidence D.reducedTree.support),r))

theorem cellPeriod_eq (β : Sensitivity) (v : Valuation (Incidence D.reducedTree.support)) :
    cellPeriod D R β v = scoreStep D.reducedTree cell (conditionalRewards D R) β v := by
  ext U hU
  have hm (w : Menu D.reducedTree.support) (i : Incidence D.reducedTree.support) :
      Measurable (fun r : ℝ => ((cell w).val,i,r)) := by fun_prop
  rw [scoreStep_apply D.reducedTree cell (conditionalRewards D R) β v hU]
  simp only [cellPeriod,sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (hm _ _) hU]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sum_cell D.reducedTree,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [choice_in_row,fiberLaw_eq,smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

/-- At every pre-decision state, the joint cell and reward event factors
into its positive menu mass, the row logit and the fixed physical mixture. -/
theorem cell_event [MeasurableSingletonClass (Incidence D.reducedTree.support)]
    (β : Sensitivity) (v : Valuation (Incidence D.reducedTree.support))
    (w : Menu D.reducedTree.support) (s : ↥w.val) {U : Set ℝ} (hU : MeasurableSet U) :
    cellPeriod D R β v ({(cell w).val} ×ˢ ({⟨w,s⟩} ×ˢ U)) =
      ENNReal.ofReal (rawMenuMass D (D.originalMenu w.val) *
        logit β (row D.reducedTree v w) w.val s.val) *
        mixture D R (D.originalMenu w.val) s.val.val U := by
  let i : Incidence D.reducedTree.support := ⟨w,s⟩
  let V := {(cell w).val} ×ˢ ({i} ×ˢ U)
  have hV : MeasurableSet V := (measurableSet_singleton _).prod
    ((measurableSet_singleton _).prod hU)
  rw [cellPeriod_eq,scoreStep_apply D.reducedTree cell (conditionalRewards D R) β v hV,
    Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single i]
    · have hpre : (fun r => ((cell w).val,i,r)) ⁻¹' V = U := by ext; simp [V]
      rw [hpre,physical_mass,ENNReal.ofReal_mul (row_mass D w).le,mul_assoc]
      rw [show i = ⟨w,s⟩ from rfl,choice_in_row]
      rfl
    · intro j _ hj
      have hpre : (fun r => ((cell w).val,j,r)) ⁻¹' V = ∅ := by ext; simp [V,hj]
      rw [hpre,measure_empty,mul_zero]
    · exact fun hn => False.elim (hn ((member w i).mpr rfl))
  · intro u _ hu
    have hd : (cell u).val ≠ (cell w).val :=
      fun h => hu (cell_injective (Subtype.ext h))
    have hpre (j : Incidence D.reducedTree.support) :
        (fun r => ((cell u).val,j,r)) ⁻¹' V = ∅ := by ext; simp [V,hd]
    simp only [hpre,measure_empty,mul_zero,Finset.sum_const_zero]
  · exact fun hn => False.elim (hn (Finset.mem_univ _))

end CQL.MenuScores
