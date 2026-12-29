module

public import CQL.Dynamics.LocalCorrespondence

/-!
# The joint differential equation in its relative, open tangent chart

Appendix A.7, lines 412–432 (PDF p. 52). The affine chart is an isometry
on all perturbations and covers the positive mass-one states on an open set.
Both trajectory directions and the derivative at the origin below use the
actual asynchronous drift.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CQL

variable {S : Type*} [Fintype S]

/-- The differential of every affine joint chart is the same tangent inclusion. -/
def jointTangentInclusionL : (Valuation S × frequencyTangent S) →L[ℝ] (Valuation S × Valuation S) :=
  (ContinuousLinearMap.id ℝ (Valuation S)).prodMap (frequencyTangent S).subtypeL

/-- A continuous linear left inverse of the tangent inclusion. Its value on tangent
vectors is independent of the chosen linear complement. -/
def jointTangentProjection : (Valuation S × Valuation S) →L[ℝ] (Valuation S × frequencyTangent S) :=
  LinearMap.toContinuousLinearMap (@jointTangentInclusionL S _).toLinearMap.leftInverse

private theorem project_inclusion (h : Valuation S × frequencyTangent S) :
    jointTangentProjection (jointTangentInclusion h) = h :=
  LinearMap.leftInverse_apply_of_inj
    (f := (@jointTangentInclusionL S _).toLinearMap)
    (LinearMap.ker_eq_bot.mpr isometry_jointTangentInclusion.injective) h

private theorem inclusion_project {k : Valuation S × Valuation S} (hk : k.2 ∈ frequencyTangent S) :
    jointTangentInclusion (jointTangentProjection k) = k := by
  let h : Valuation S × frequencyTangent S := (k.1, ⟨k.2, hk⟩)
  exact congrArg jointTangentInclusion (project_inclusion h)

@[simp] theorem jointTangentChart_zero (q : Valuation S × Valuation S) : jointTangentChart q 0 = q :=
  add_zero q

theorem hasFDerivAt_jointTangentChart (q : Valuation S × Valuation S) (h : Valuation S × frequencyTangent S) :
    HasFDerivAt (jointTangentChart q) jointTangentInclusionL h :=
  jointTangentInclusionL.hasFDerivAt.const_add q

private def tangentCoordinates (q z : Valuation S × Valuation S) : Valuation S × frequencyTangent S :=
  jointTangentProjection (z - q)

private theorem coordinates_chart (q : Valuation S × Valuation S) (h : Valuation S × frequencyTangent S) :
    tangentCoordinates q (jointTangentChart q h) = h := by
  simp [tangentCoordinates, jointTangentChart, project_inclusion]

private theorem coordinates_mem_and_chart {q z : Valuation S × Valuation S}
    (hq : q ∈ jointStateDomain S) (hz : z ∈ jointStateDomain S) :
    tangentCoordinates q z ∈ jointTangentChartDomain q ∧ jointTangentChart q (tangentCoordinates q z) = z := by
  obtain ⟨h, hh, rfl⟩ := (bijOn_jointTangentChart hq).surjOn hz
  rw [coordinates_chart]
  exact ⟨hh, rfl⟩

variable [DecidableEq S] (T : ReducedTree S) (β : Sensitivity)

/-- The asynchronous vector field expressed in the chart centered at `q`. -/
def relativeJointDrift (q : Valuation S × Valuation S) (h : Valuation S × frequencyTangent S) :
    Valuation S × frequencyTangent S := jointTangentProjection (jointDrift T β (jointTangentChart q h))

theorem relativeJointDrift_embedded {q : Valuation S × Valuation S} (hq : q ∈ jointStateDomain S)
    {h : Valuation S × frequencyTangent S} (hh : h ∈ jointTangentChartDomain q) :
    jointTangentInclusion (relativeJointDrift T β q h) = jointDrift T β (jointTangentChart q h) :=
  inclusion_project (jointDrift_frequency_mem_tangent T β ((bijOn_jointTangentChart hq).mapsTo hh))

theorem contDiffOn_relativeJointDrift (q : Valuation S × Valuation S) :
    ContDiffOn ℝ ∞ (relativeJointDrift T β q) (jointTangentChartDomain q) := by
  have hc : ContDiff ℝ ∞ (jointTangentChart q) := by
    change ContDiff ℝ ∞ (fun h => q + (@jointTangentInclusionL S _) h)
    exact (contDiff_const (c := q)).add (@jointTangentInclusionL S _).contDiff
  exact jointTangentProjection.contDiff.comp_contDiffOn ((contDiffOn_jointDrift T β).comp
    (hc.contDiffOn (s := jointTangentChartDomain q))
    (fun _ hh => ⟨mem_univ _, mem_positiveFrequencyDomain.mpr hh⟩))

theorem relativeJointDrift_eq_zero (v : Valuation S) (hv : IsSVE T β v) :
    relativeJointDrift T β (v, propensity T β v) 0 = 0 := by
  have hx := propensity_mem_positiveSimplex T β v
  have he := (jointDrift_eq_zero_iff T β v ⟨_, hx⟩).mpr ⟨hv, rfl⟩
  simp [relativeJointDrift, he]

theorem fderiv_relativeJointDrift (v : Valuation S) (hv : IsSVE T β v) :
    (fderiv ℝ (relativeJointDrift T β (v, propensity T β v)) 0).toLinearMap =
      jointTangentJacobian T β v := by
  let q := (v, propensity T β v)
  have dj : DifferentiableAt ℝ (jointDrift T β) (jointTangentChart q 0) := by
    rw [jointTangentChart_zero]
    exact differentiableAt_jointDrift_equilibrium T β v
  have d := jointTangentProjection.hasFDerivAt.comp 0
    (dj.hasFDerivAt.comp 0 (hasFDerivAt_jointTangentChart q 0))
  rw [show fderiv ℝ (relativeJointDrift T β q) 0 = _ from d.fderiv]
  apply LinearMap.ext
  intro h
  change jointTangentProjection (fderiv ℝ (jointDrift T β) (jointTangentChart q 0)
    (jointTangentInclusion h)) = jointTangentJacobian T β v h
  rw [jointTangentChart_zero, ← jointTangentJacobian_eq_fderiv T β v hv, project_inclusion]

/-- The intrinsic equation uses ordinary derivatives on an open subset of a normed space. -/
def IsRelativeJointTrajectoryOn (q : Valuation S × Valuation S)
    (w : ℝ → Valuation S × frequencyTangent S) (I : Set ℝ) : Prop :=
  MapsTo w I (jointTangentChartDomain q) ∧ IsIntegralCurveOn w (fun _ => relativeJointDrift T β q) I

theorem IsRelativeJointTrajectoryOn.toJoint {q : Valuation S × Valuation S} (hq : q ∈ jointStateDomain S)
    {w : ℝ → Valuation S × frequencyTangent S} {I : Set ℝ} (hw : IsRelativeJointTrajectoryOn T β q w I) :
    IsJointTrajectoryOn T β (jointTangentChart q ∘ w) I := by
  refine ⟨(bijOn_jointTangentChart hq).mapsTo.comp hw.1, fun t ht => ?_⟩
  exact ((hasFDerivAt_jointTangentChart q _).comp_hasDerivWithinAt t (hw.2 t ht)).congr_deriv
    (relativeJointDrift_embedded T β hq (hw.1 ht))

/-- Every joint trajectory with the given initial chart coordinates lifts to an intrinsic
trajectory, including on time sets that do not constrain the curve outside themselves. -/
theorem IsJointTrajectoryOn.exists_relative_lift {q : Valuation S × Valuation S} (hq : q ∈ jointStateDomain S)
    {r : Valuation S × frequencyTangent S} {z : ℝ → Valuation S × Valuation S} {I : Set ℝ}
    (h₀ : z 0 = jointTangentChart q r) (hz : IsJointTrajectoryOn T β z I) :
    ∃ w, w 0 = r ∧ IsRelativeJointTrajectoryOn T β q w I ∧ EqOn (jointTangentChart q ∘ w) z I := by
  let w := tangentCoordinates q ∘ z
  have hw (t : ℝ) (ht : t ∈ I) := coordinates_mem_and_chart hq (hz.1 ht)
  refine ⟨w, (congrArg (tangentCoordinates q) h₀).trans (coordinates_chart q r),
    ⟨fun t ht => (hw t ht).1, fun t ht => ?_⟩, fun t ht => (hw t ht).2⟩
  have d := jointTangentProjection.hasFDerivAt.comp_hasDerivWithinAt t ((hz.2 t ht).sub_const q)
  apply d.congr_deriv
  change jointTangentProjection (jointDrift T β (z t)) = jointTangentProjection (jointDrift T β
    (jointTangentChart q (tangentCoordinates q (z t))))
  rw [(hw t ht).2]

end CQL
