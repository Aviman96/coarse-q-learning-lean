module

public import CQL.Probability.RateAvoidance
public import CQL.Welfare.RobustEscapeOrder
public import CQL.Examples.CyclingObjective
public import CQL.Examples.CyclingUniqueness
import CQL.Probability.CalendarCalibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observable nonconvergence on the centered five-alternative example

December E.1(v), lines 5177 and 5310–5352. The projected energy
grows to first order at rate twice (β/8 − 1). A positive rate suffices
for almost-sure avoidance even just above β = 8. This proof neither uses
nor establishes selection of a periodic orbit.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust
open Probability

universe a i w

/-- The original, unperturbed example in the common three-menu chart. -/
def centeredTable : Θ := parametersEquivProd CQL.Cycling.support baseTree.parameters

theorem centeredTable_tree : centeredTable.tree = baseTree := rfl

theorem centeredTable_matrix (β : Sensitivity) :
    centeredTable.focusMatrix (shares β 0) = !![1/4,-1/4;1/4,0] := by
  have ha : centeredTable.a = 1/3 := rfl
  have hb : centeredTable.b = 1/3 := rfl
  have hc : centeredTable.c = 1/3 := rfl
  have hv : centeredTable.v = 1 := rfl
  have hw : centeredTable.w = -1 := rfl
  have hz : centeredTable.z = 3/2 := rfl
  have ht : centeredTable.t = -(3/2)/2 := rfl
  norm_num [shares, Real.sigmoid_zero, Θ.focusMatrix, Θ.Bq, Θ.Br, Θ.Cr, Θ.X, Θ.Y,
    ha,hb,hc,hv,hw,hz,ht]

theorem centeredTable_fixed (β : Sensitivity) : centeredTable.field β (shares β 0) = 0 :=
  centeredTable.zero_of_sve (CQL.Cycling.isSVE_zero (3/2) β)

theorem centeredTable_slope (β : Sensitivity) (u : ℝ × ℝ) :
    energySlope u (fderiv ℝ (centeredTable.field β) (shares β 0) u) =
      2 * ((β : ℝ)/8 - 1) * planarEnergy u := by
  rw [centeredTable.field_derivative_apply (centeredTable_fixed β), centeredTable_matrix]
  norm_num [energySlope, planarEnergy]
  ring

theorem centeredTable_source {β : Sensitivity} (hb : (8 : ℝ) < β) :
    RateSource centeredTable β (shares β 0) (min 1 ((β : ℝ)/8 - 1)) := by
  refine ⟨centeredTable_fixed β, lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  intro u
  rw [centeredTable_slope]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) (energy_nonneg u)

theorem centeredTable_avoidance {β : Sensitivity} (hb : (8 : ℝ) < β) :
    EquilibriumNonconvergence.{a,i,w} centeredTable β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ ht hs hm v hv
  have h : IsSVE baseTree β (v ∘ e.symm) := (ht.sve_iff β v).mp hv
  have hv0 := ((base_equilibrium β).1 _).mp h
  filter_upwards [(centeredTable_source hb).physical_avoidance ht hs hm] with x hx hc
  apply hx
  rw [← hv0, ← escapePoint_relabel ht hv]
  exact ((contDiff_jointToSufficient.continuous.comp
    (TableRelabel.state_continuous e)).tendsto _).comp hc

/-- Every realization, with its own law, prior and finite initial valuation.
The three observables all fail to converge on a single probability-one event. -/
theorem centeredTable_variation {β : Sensitivity} (hb : (8 : ℝ) < β) :
    PhysicalVariation.{a,i,w} centeredTable β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  have hu : ∃! v, IsSVE centeredTable.tree β v := by
    rw [centeredTable_tree]
    exact ⟨0, ((base_equilibrium β).1 _).mpr rfl, fun v hv => ((base_equilibrium β).1 v).mp hv⟩
  obtain ⟨v,hv,huniq⟩ := (rel.unique_sve_iff β).mpr hu
  have hw : centeredTable.w < centeredTable.v := by change (-1:ℝ) < 1; norm_num
  have ht : centeredTable.t < centeredTable.z := by change (-(3/2):ℝ)/2 < 3/2; norm_num
  have hβ : 0 < β := by change (0:ℝ) < β; linarith
  filter_upwards [centeredTable_avoidance hb rel hs hm v hv, hs.pathCalibration hm,
    variation_of_no_joint_limit rel hw ht hβ hs hm] with x hex hcal hvar
  apply hvar
  rintro ⟨z,hz⟩
  have hc := hcal.2 z.1 hz.fst_nhds
  have hlim := hz.fst_nhds.prodMk_nhds hc.2.2.1
  rw [huniq _ hc.1] at hlim
  exact hex hlim

theorem centeredTable_relabel (K : WithinClassKernel Objective.classOf) :
    TableRelabel (Objective.model (3/2) K).reducedTree centeredTable.tree
      (Objective.activeEquiv (3/2) K) := by
  let D := Objective.model (3/2) K
  have hor (ω : Finset D.ActiveClass) : ω.image (Objective.activeEquiv (3/2) K) = D.originalMenu ω := by
    rw [ObjectiveModel.originalMenu, Finset.map_eq_image]
    rfl
  constructor
  · intro ω
    rw [hor]
    exact Objective.reduced_mass_eq _ K ω
  intro ω i hi
  rw [hor]
  exact Objective.reduced_payoff_eq _ K ω.property hi

theorem centered_observables {Ω : Type w} [MeasurableSpace Ω]
    {β : Sensitivity} (hb : (8 : ℝ) < β) (K : WithinClassKernel Objective.classOf)
    {R : RewardLaws Objective.Alternatives} {X : Draws Ω Objective.Alternatives Classes}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior Classes} {v₀ : Valuation Classes}
    {M₂ : ℝ} (hs : ObjectiveSampling (Objective.model (3/2) K) R X P β κ v₀)
    (hm : RewardMoments (Objective.model (3/2) K) R M₂) :
    ∀ᵐ x ∂P, ObservableVariation (Objective.model (3/2) K).reducedTree β
      (jointObservationState (Objective.model (3/2) K) X κ v₀ x) :=
  centeredTable_variation hb (centeredTable_relabel K) hs hm

end CQL.Cycling.Robust
