module

public import CQL.ScoreBoundaries.Robust
import Mathlib.Tactic.NormNum

/-!
# Calibration, ordering and the open obstruction

December 24, lines 1279–1308. The scores need only converge at A and B.
The deterministic own-payoff and constant-observation formulations are
sufficient alternatives. The open set can be chosen before the learner
and the probability space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.ScoreCompletion
open ConflictingMenus ConflictingMenus.Label ScoreBoundaries OnlineWelfare

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- The first alternative allows noisy observations. The other two use
the deterministic table, with no restriction on the assessment of C
needed in the own-observation alternative. -/
def EndpointConditions (X : Process illustration.tree P) : Prop :=
  (X.CalibratedAt A (3/5) ∧ X.CalibratedAt B (2/5)) ∨
  (X.DeterministicRewards ∧ (X.ConstantPayoffCalibrated ∨
    ∃ W : OwnWeights Label Ω, W.Aggregates X A ∧ W.Aggregates X B))

theorem calibrated_ceiling [IsProbabilityMeasure P] (X : Process illustration.tree P)
    (hp : X.UsesCommonBinary ∨ X.UsesLogit) (hc : EndpointConditions X) :
    (∀ᵐ x ∂P, ∀ᶠ k in atTop, X.score k x B < X.score k x A ∧
      (X.profile k x).val menuAC C ≤ (X.profile k x).val menuBC C) ∧
    X.Bounds (1/2) ∧ (1/2 : ℝ) < 7/10 ∧ coarseWelfare illustration.tree = 7/10 := by
  have he : X.CalibratedAt A (3/5) ∧ X.CalibratedAt B (2/5) := by
    rcases hc with h | ⟨hd,hc⟩
    · exact h
    have ha := X.constantObservations_of_homogeneous hd (homogeneous_A illustration)
    have hb := X.constantObservations_of_homogeneous hd (homogeneous_B illustration)
    rcases hc with h | ⟨W,hw,hw'⟩
    · exact ⟨h A _ ha,h B _ hb⟩
    · exact ⟨W.calibratedAt X hw ha,W.calibratedAt X hw' hb⟩
  have hcommon : X.UsesCommonBinary := hp.elim id fun h => h.commonBinary
  obtain ⟨Q,_,hq⟩ := hcommon.familyProfile
  obtain ⟨bound,oracle⟩ := endpoint_bound X he.1 he.2 hp
  refine ⟨?_,bound,by norm_num,oracle⟩
  filter_upwards [he.1,he.2,hq] with x ha hb h
  filter_upwards [hb.eventually_lt ha (by norm_num)] with k hk
  refine ⟨hk,?_⟩
  rw [h k, binaryProfile_ac_C, binaryProfile_bc_C]
  exact (Q k x).anti_second _ hk.le

/-- Each tree uses its own positive path cost and its own oracle. -/
def PositiveGap (p : Parameters support) : Prop :=
  UniqueBest ⟨support,p⟩ oracleSelector ∧
  payoffMax ⟨support,p⟩ B < payoffMin ⟨support,p⟩ A ∧
  0 < obstruction.cost ⟨support,p⟩ ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Process ⟨support,p⟩ P), X.UsesCommonBinary ∨ X.UsesLogit →
    ((X.IntervalCalibrated B ∧ X.IntervalCalibrated A) ∨
      ∃ W : OwnWeights Label Ω, X.DeterministicRewards ∧ W.Aggregates X B ∧ W.Aggregates X A) →
    X.Bounds (coarseWelfare ⟨support,p⟩ - obstruction.cost ⟨support,p⟩)

theorem open_obstruction :
    ∃ U : Set (Parameters support), IsOpen U ∧ illustration.tree.parameters ∈ U ∧
      ∀ p ∈ U, PositiveGap.{u} p := by
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp
    (path_bounds_nearby illustration.tree.parameters obstruction le_rfl low_best separated)
  refine ⟨U,ho,hm,?_⟩
  intro p h
  obtain ⟨best,sep,cost⟩ := hU h
  refine ⟨best,sep,cost,?_⟩
  intro Ω _ P _ X hp hc
  have pol : X.UsesLogit ∨ X.UsesPathBinary obstruction := hp.symm.imp_right common_path
  rcases hc with ⟨hb,ha⟩ | ⟨W,hd,hb,ha⟩
  · exact path_bounds X obstruction best acyclic le_rfl sep hb ha pol
  · exact path_bounds_of_weights X W obstruction best acyclic le_rfl sep hd hb ha pol

end CQL.ScoreCompletion
