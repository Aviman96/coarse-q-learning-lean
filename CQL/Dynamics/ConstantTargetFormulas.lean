module

public import CQL.Core.ConstantTarget
public import CQL.Dynamics.SufficientCoordinates
public import CQL.Dynamics.FrequencyFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant targets on an arbitrary time window

Proposition A.8, Appendix A, lines 434–453 (physical PDF page 52).
The normalized valuation and the sufficient-statistic residual solve
the scalar unit-decay equation coordinatewise.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

private theorem unitDecay {a b : ℝ} {x : ℝ → ℝ}
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (-x u) (Icc a b) u) {t : ℝ} (ht : t ∈ Icc a b) :
    x t = Real.exp (-(t-a)) * x a := by
  simpa using relaxation_integral_eq (f := fun _ => 0)
    (fun u hu => by simpa using hx u hu) continuousOn_const ht

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
variable {c : Valuation S} {a b t : ℝ}

/-- The normalized solution starting at time `a`. -/
theorem IsNormalizedTrajectoryOn.constantTarget_formula {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Icc a b)) (hc : ∀ v, assessment T β v = c)
    (ht : t ∈ Icc a b) : v t = c + Real.exp (-(t-a)) • (v a - c) := by
  funext s
  have hd (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt (fun j => v j s - c s)
      (-(v u s - c s)) (Icc a b) u := by
    apply ((hasDerivWithinAt_pi.mp (hv u hu) s).sub_const (c s)).congr_deriv
    change assessment T β (v u) s - v u s = -(v u s - c s)
    rw [hc]; ring
  have he := unitDecay hd ht
  change v t s = c s + Real.exp (-(t-a)) * (v a s - c s)
  linarith

/-- The coordinatewise residual identity for the sufficient-statistic trajectory. -/
theorem IsSufficientTrajectoryOn.constantTarget_residual {w : ℝ → Valuation S × Valuation S}
    (hw : IsSufficientTrajectoryOn T β w (Icc a b)) (hc : ∀ v, assessment T β v = c)
    (ht : t ∈ Icc a b) :
    (w t).2 - c * (w t).1 = Real.exp (-(t-a)) • ((w a).2 - c * (w a).1) := by
  funext s
  exact unitDecay (x := fun u => (w u).2 s - c s * (w u).1 s)
    (fun _ hu => hasDerivWithinAt_pi.mp (hw.hasDerivWithinAt_sub_const_mul hc hu) s) ht

/-- At each class the joint valuation error has the ratio of initial to current
frequency as well as the unit exponential factor. -/
theorem IsJointTrajectoryOn.constantTarget_formula {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Icc a b)) (hc : ∀ v, assessment T β v = c)
    (ht : t ∈ Icc a b) (s : S) :
    (z t).1 s - c s = ((z a).2 s / (z t).2 s) * ((z a).1 s - c s) * Real.exp (-(t-a)) := by
  have he := congrFun (hz.toSufficient.constantTarget_residual hc ht) s
  change (z t).2 s * (z t).1 s - c s * (z t).2 s =
    Real.exp (-(t-a)) * ((z a).2 s * (z a).1 s - c s * (z a).2 s) at he
  field_simp [((hz.1 ht).2.1 s).ne']
  linarith only [he]

/-- A valuation coordinate stays between its initial value and its constant target.
Consequently the whole valuation remains at most its initial sup distance from the target. -/
theorem IsJointTrajectoryOn.dist_constantTarget_le {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Icc a b)) (hc : ∀ v, assessment T β v = c)
    (ht : t ∈ Icc a b) : dist (z t).1 c ≤ dist (z a).1 c := by
  refine (dist_pi_le_iff dist_nonneg).2 fun s => ?_
  let d := dist (z a).1 c
  have hinit : |(z a).1 s - c s| ≤ d := dist_le_pi_dist (z a).1 c s
  have hd := abs_le.mp hinit
  have hs := mem_Icc_of_relaxation (u := fun u => (z u).1 s) (target := fun _ => c s)
    (rate := fun j => propensity T β (z j).1 s / (z j).2 s)
    (fun j hj => by simpa only [← hc (z j).1] using (jointTrajectory_deriv_coords hz.2 hj s).1)
    (fun j hj => div_pos (propensity_pos T β _ _) ((hz.1 hj).2.1 s))
    (L := c s - d) (U := c s + d)
    (fun _ _ => ⟨sub_le_self _ dist_nonneg, le_add_of_nonneg_right dist_nonneg⟩)
    ⟨by linarith [hd.1],by linarith [hd.2]⟩ ht
  exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩

end CQL
