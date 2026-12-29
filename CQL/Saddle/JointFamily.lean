module

public import CQL.Saddle.Choice

/-!
# The two fields in common coordinates

The second component of the physical drift lies in the sum-zero
tangent space on every chart, even in the real extension. Projecting
therefore preserves the valuation equation exactly.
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

def factor (z : Extended S) :=
  probabilities T (model v z) / mass T β v z

def raw (z : Extended S) : Valuation S × Valuation S :=
  (factor T β v z * normalized T (model v z),
    probabilities T (model v z) - mass T β v z)

def physical (z : Extended S) : Tangent S :=
  jointTangentProjection (raw T β v z)

theorem physical_eq (b : Sensitivity) :
    (fun h => physical T β v (h,(b:ℝ))) =
      relativeJointDrift T b (v,propensity T β v) := by
  funext h
  have he : normalized T (v + h.1,(b:ℝ)) = normalizedDrift T b (v + h.1) :=
    congrFun (normalized_eq T b) _
  unfold physical raw factor model
  rw [probabilities_eq,he]
  rfl

theorem physical_embedded (z : Extended S) :
    jointTangentInclusion (physical T β v z) = raw T β v z := by
  apply project_coords
  rw [mem_frequencyTangent]
  change ∑ i, (probabilities T (model v z) i - mass T β v z i) = 0
  rw [Finset.sum_sub_distrib,probabilities_sum,mass_sum,sub_self]

theorem projected :
    (fun z => (physical T β v z).1) =
      fun z => factor T β v z * normalized T (model v z) :=
  funext fun z => congrArg Prod.fst (physical_embedded T β v z)

theorem factor_one : factor T β v (center β S) = 1 := by
  funext i
  simp only [factor,model_center,mass_center,probabilities_eq,Pi.div_apply,Pi.one_apply]
  exact div_self (propensity_pos T β v i).ne'

theorem factor_smooth : ContDiffAt ℝ ∞ (factor T β v) (center β S) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h := (probabilities_smooth T).comp (model_smooth v)
  exact (contDiff_pi.mp h i).contDiffAt.div (contDiff_pi.mp (mass_smooth T β v) i).contDiffAt
    (by rw [mass_center]; exact (propensity_pos T β v i).ne')

theorem physical_smooth : ContDiffAt ℝ ∞ (physical T β v) (center β S) := by
  have hu := (normalized_smooth T (model v (center β S))).comp (center β S)
    (model_smooth v).contDiffAt
  have hh : ContDiffAt ℝ ∞ (raw T β v) (center β S) :=
    ((factor_smooth T β v).mul hu).prodMk
      (((probabilities_smooth T).comp (model_smooth v)).sub (mass_smooth T β v)).contDiffAt
  exact jointTangentProjection.contDiff.contDiffAt.comp _ hh

theorem physical_zero (hv : IsSVE T β v) : physical T β v (center β S) = 0 :=
  (congrFun (physical_eq T β v β) 0).trans (relativeJointDrift_eq_zero T β v hv)

theorem physical_horizontal (hv : IsSVE T β v) :
    horizontal (physical T β v) (center β S) = jointTangentJacobian T β v := by
  rw [horizontal_eq ((physical_smooth T β v).differentiableAt (by simp))]
  change (fderiv ℝ (fun y => physical T β v (y,(β:ℝ))) 0).toLinearMap = _
  rw [physical_eq,fderiv_relativeJointDrift T β v hv]

end CQL.Saddle
