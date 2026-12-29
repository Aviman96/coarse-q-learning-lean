module

public import CQL.ScoreBoundaries.Endpoints
public import CQL.Welfare.OnlineImpossibility
import Mathlib.Tactic.FinCases

/-!
# A positive welfare gap on an open set of primitives

Both the mass simplex and all incident payoff coordinates vary at the
given support. The bound uses the two endpoint scores alone.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label OnlineWelfare

def obstruction : EfficientPath oracleSelector 2 where
  node := ![B,C,A]
  menu := ![menuBC,menuAC]
  distinct := by intro i j; fin_cases i <;> fin_cases j <;> decide
  wins := by intro i; fin_cases i <;> decide
  rival := by intro i; fin_cases i <;> decide

theorem acyclic : ComparisonAcyclic (EfficientEdge oracleSelector) := by
  intro s h
  exact lt_irrefl _ (score_lt_of_transGen (isStrictSelector_iff_edge.mp oracle_strict) h)

theorem separated :
    payoffMax illustration.tree B < payoffMin illustration.tree A := by
  have hb : payoffMax illustration.tree B ≤ illustration.b :=
    Finset.sup'_le _ _ fun w hw => (homogeneous_B illustration w (mem_menusFor.mp hw)).le
  have ha : illustration.a ≤ payoffMin illustration.tree A :=
    Finset.le_inf' _ _ fun w hw => (homogeneous_A illustration w (mem_menusFor.mp hw)).ge
  exact hb.trans_lt (illustration.b_lt_a.trans_le ha)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem common_path {q : Parameters support} {X : Process ⟨support,q⟩ P}
    (h : X.UsesCommonBinary) : X.UsesPathBinary obstruction := by
  obtain ⟨Q,hk,hp⟩ := h
  have pair : ∀ i : Fin 2, (obstruction.menu i).val =
      {obstruction.node i.castSucc, obstruction.node i.succ} := by decide
  refine ⟨Q,hk,pair,?_⟩
  filter_upwards [hp] with x hx k i
  exact hx k _ _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

variable [IsProbabilityMeasure P]

theorem nearby_gap (P : Measure Ω) [IsProbabilityMeasure P] :
    ∀ᶠ q in 𝓝 illustration.tree.parameters,
      0 < obstruction.cost ⟨support,q⟩ ∧
      ∀ X : Process ⟨support,q⟩ P, X.UsesCommonBinary ∨ X.UsesLogit →
        ((X.IntervalCalibrated B ∧ X.IntervalCalibrated A) ∨
          ∃ W : OwnWeights Label Ω, X.DeterministicRewards ∧
            W.Aggregates X B ∧ W.Aggregates X A) →
        X.Bounds (coarseWelfare ⟨support,q⟩ - obstruction.cost ⟨support,q⟩) := by
  filter_upwards [path_bounds_nearby illustration.tree.parameters obstruction
    le_rfl low_best separated] with q h
  refine ⟨h.2.2,?_⟩
  intro X hp hc
  have hpol : X.UsesLogit ∨ X.UsesPathBinary obstruction := hp.symm.imp_right common_path
  rcases hc with ⟨hb,ha⟩ | ⟨W,hd,hb,ha⟩
  · exact path_bounds X obstruction h.1 acyclic le_rfl h.2.1 hb ha hpol
  · exact path_bounds_of_weights X W obstruction h.1 acyclic le_rfl h.2.1 hd hb ha hpol

theorem endpoint_bound (X : Process illustration.tree P)
    (ha : X.CalibratedAt A (3/5)) (hb : X.CalibratedAt B (2/5))
    (h : X.UsesCommonBinary ∨ X.UsesLogit) :
    X.Bounds (1/2) ∧ coarseWelfare illustration.tree = 7/10 := by
  have hx := family_bounds illustration X ha hb h
  rw [illustration_values.2.1] at hx
  exact ⟨hx,illustration_values.1⟩

end CQL.ScoreBoundaries
