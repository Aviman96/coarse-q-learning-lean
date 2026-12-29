module

public import CQL.Hopf.Tube
public import CQL.Examples.CyclingJointLinearization
public import CQL.Examples.CyclingForward
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lifting the joint field to direction, corrected radius and discrepancies

This is a chart of the original five-dimensional joint system. In particular
the angular and radial velocities use the *current* valuation off the
invariant plane, computed from all three discrepancy variables.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

abbrev ErrorVector := Valuation Classes
abbrev Lift := X × ErrorVector

def coords (s : ℝ) (z : Lift) : JointChart := (point s z.1.1 z.1.2,z.2)

def state (s : ℝ) (z : Lift) : State := chartState (coords s z)

def cartesian (s : ℝ) (z : Lift) : Pair :=
  fromVelocity s (chartDrift (beta s) (coords s z)).1

def angularSpeed (s : ℝ) (z : Lift) : ℝ :=
  tangent z.1.1 (cartesian s z) / radius s z.1.1 z.1.2

def radialSpeed (s : ℝ) (z : Lift) : ℝ :=
  (radial z.1.1 (cartesian s z) - angularSpeed s z * da s z.1.1 z.1.2) /
    dr s z.1.1 z.1.2

def lifted (s : ℝ) (z : Lift) : Lift :=
  ((angularSpeed s z • spin z.1.1,radialSpeed s z),-z.2)

def forcing (s : ℝ) (z : Lift) : ℝ :=
  radialSpeed s z - angularSpeed s z * flow s z.1.1 z.1.2

theorem chartState_on_plane (p : Pair) : chartState (p,0) = planePoint p := by
  simp [chartState]

theorem chartDrift_on_plane (β : Sensitivity) {p : Pair} (hp : p ∈ chartDomain) :
    (chartDrift β (p,0)).1 = planarDrift β p := by
  simp [chartDrift,chartState_on_plane,planePoint_valuation hp,planarDrift]

theorem fromVelocity_toVelocity {s : ℝ} (hs : 0 < s) (v : Pair) :
    fromVelocity s (toVelocity s v) = v := by
  apply Prod.ext <;> dsimp [toVelocity,fromVelocity,mid] <;> field_simp
  ring

namespace Small

variable {s : ℝ} (h : Small s)
include h

theorem projected_motion {x : X} (hx : x ∈ annulus) (e : ErrorVector) :
    motion s x.1 x.2 (angularSpeed s (x,e)) (radialSpeed s (x,e)) =
      (chartDrift (beta s) (coords s (x,e))).1 := by
  have hf := h.2 x hx
  have hd : dr s x.1 x.2 ≠ 0 := hf.monotone.ne'
  have hr : radius s x.1 x.2 ≠ 0 := hf.positive.ne'
  have e₁ : dr s x.1 x.2 * radialSpeed s (x,e) + angularSpeed s (x,e)*da s x.1 x.2 =
      radial x.1 (cartesian s (x,e)) := by
    rw [radialSpeed,mul_div_cancel₀ _ hd,sub_add_cancel]
  have e₂ : radius s x.1 x.2 * angularSpeed s (x,e) = tangent x.1 (cartesian s (x,e)) := by
    rw [angularSpeed,mul_div_cancel₀ _ hr]
  rw [motion,e₁,e₂,decompose _ _ hx.1,cartesian,toVelocity_fromVelocity h.1]

theorem cartesian_zero {x : X} (hx : x ∈ annulus) :
    cartesian s (x,0) = scaled s (polar s x.1 x.2) := by
  have hf := h.2 x hx
  have hm : point s x.1 x.2 ∈ chartDomain := square_subset_chartDomain hf.interior
  rw [cartesian,coords,chartDrift_on_plane _ hm,point,scaled_eq _ _ hf.regular,
    fromVelocity_toVelocity h.1]

theorem angular_zero {x : X} (hx : x ∈ annulus) : angularSpeed s (x,0) = speed s x.1 x.2 := by
  have hr : radius s x.1 x.2 ≠ 0 := (h.2 x hx).positive.ne'
  rw [angularSpeed,h.cartesian_zero hx,scaled_tangent s hx.1 _ hr,mul_div_cancel_left₀ _ hr]

theorem radial_zero {x : X} (hx : x ∈ annulus) :
    radialSpeed s (x,0) = speed s x.1 x.2 * flow s x.1 x.2 := by
  have hd : dr s x.1 x.2 ≠ 0 := (h.2 x hx).monotone.ne'
  have hw := (h.speed_pos hx.1 hx.2).ne'
  simp only [radialSpeed,h.cartesian_zero hx,h.angular_zero hx,scaled_radial,add_sub_cancel_right,
    flow,rate]
  field_simp

theorem forcing_zero {x : X} (hx : x ∈ annulus) : forcing s (x,0) = 0 := by
  rw [forcing,h.radial_zero hx,h.angular_zero hx,sub_self]

end Small

@[fun_prop] theorem chartState_smooth : ContDiff ℝ 1 chartState := by
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i <;>
    fin_cases i <;> dsimp [chartState,planePoint] <;> fun_prop

theorem chartDrift_smooth (β : Sensitivity) (z : JointChart) (hz : z.1 ∈ chartDomain) :
    ContDiffAt ℝ 1 (chartDrift β) z := by
  have hs : ContDiff ℝ 1 Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hm := (chartState_admissible z).mpr hz
  have hv : ContDiffAt ℝ 1 (fun u : JointChart => (chartState u).2 / (chartState u).1) z := by
    refine contDiffAt_pi.mpr (fun i => ?_)
    exact (contDiffAt_pi.mp chartState_smooth.snd.contDiffAt i).div
      (contDiffAt_pi.mp chartState_smooth.fst.contDiffAt i) (hm.1.1 i).ne'
  have hu : ContDiff ℝ 1 (shares β) := by unfold shares; fun_prop
  exact ((hu.contDiffAt.comp z hv).sub contDiffAt_fst).prodMk contDiffAt_snd.neg

@[fun_prop] theorem coords_smooth (s : ℝ) : ContDiff ℝ 1 (coords s) :=
  (QR_smooth.comp (f := fun z : Lift => (z.1,s)) (by fun_prop)).prodMk contDiff_snd

@[fun_prop] theorem state_smooth (s : ℝ) : ContDiff ℝ 1 (state s) :=
  chartState_smooth.comp (coords_smooth s)

end CQL.Cycling.Hopf
