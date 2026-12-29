module

public import CQL.Saddle.Normalized
public import CQL.Dynamics.RelativeJointDynamics

/-!
# Real extension of menu propensities and the physical tangent chart
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
open scoped ContDiff
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

abbrev Tangent (S : Type*) [Fintype S] := Valuation S × frequencyTangent S
abbrev Extended (S : Type*) [Fintype S] := Tangent S × ℝ

def probabilities (p : Plane S) : Valuation S := propensity T 1 (p.2 • p.1)

theorem probabilities_eq :
    probabilities T (v,(β:ℝ)) = propensity T β v := by
  have he : logitProfile T.support 1 (fun s => (β : ℝ) * v s) =
      logitProfile T.support β v := by
    apply Subtype.ext
    funext w s
    simp [logitProfile,logit,logitDenom]
  change propensity T 1 (fun s => (β : ℝ) * v s) = _
  unfold propensity
  rw [he]

theorem probabilities_smooth : ContDiff ℝ ∞ (probabilities T) :=
  (contDiff_propensity T 1).comp (contDiff_snd.smul contDiff_fst)

theorem probabilities_sum (x : Plane S) : ∑ i, probabilities T x i = 1 :=
  sum_propensity T 1 _

omit [DecidableEq S] in
theorem project_coords {u : Valuation S × Valuation S} (h : u.2 ∈ frequencyTangent S) :
    jointTangentInclusion (jointTangentProjection u) = u := by
  let y : Tangent S := (u.1, ⟨u.2,h⟩)
  have he : jointTangentProjection (jointTangentInclusion y) = y :=
    LinearMap.leftInverse_apply_of_inj
      (f := (@jointTangentInclusionL S _).toLinearMap)
      (LinearMap.ker_eq_bot.mpr isometry_jointTangentInclusion.injective) y
  exact congrArg jointTangentInclusion he

def model (v : Valuation S) (z : Extended S) : Plane S := (v + z.1.1,z.2)

def mass (z : Extended S) : Valuation S := propensity T β v + z.1.2.val

def center (β : Sensitivity) (S : Type*) [Fintype S] : Extended S := (0,(β:ℝ))

omit [DecidableEq S] in
theorem model_center : model v (center β S) = (v,(β:ℝ)) := by simp [center,model]
theorem mass_center : mass T β v (center β S) = propensity T β v := by simp [center,mass]

theorem mass_sum (z : Extended S) : ∑ i, mass T β v z i = 1 := by
  simp only [mass,Pi.add_apply,Finset.sum_add_distrib,sum_propensity,
    mem_frequencyTangent.mp z.1.2.property,add_zero]

omit [DecidableEq S] in
theorem model_smooth : ContDiff ℝ ∞ (model v) :=
  (contDiff_const.add (contDiff_fst.fst)).prodMk contDiff_snd

theorem mass_smooth : ContDiff ℝ ∞ (mass T β v) :=
  contDiff_const.add ((frequencyTangent S).subtypeL.contDiff.comp contDiff_fst.snd)

end CQL.Saddle
