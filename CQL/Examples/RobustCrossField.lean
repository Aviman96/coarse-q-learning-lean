module

public import CQL.Examples.RobustCrossChain
public import CQL.Welfare.RelabeledOrbits
public import CQL.Welfare.RobustOrbit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direction of turning in the three-menu joint field

December 24, E.7, lines 5409–5420, and F.3, lines 6309–6318.
The sign follows from the actual finite-sensitivity logits and the
two B weights. The initial label set may be arbitrary.
-/

@[expose] public section
noncomputable section

open Set

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity}

/-- At fixed first coordinate, increasing r strictly increases B, hence
strictly decreases the horizontal drift. -/
theorem first_strictAnti (hvw : θ.w < θ.v) (hb : 0 < β)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    StrictAntiOn (fun r => (θ.field β (q,r)).1) (Ioo (0:ℝ) 1) := by
  intro r hr s hs hrs
  have hx := θ.X_pos hq.2
  have hy : 0 < θ.Y r - θ.Y s := sub_pos.mpr
    (mul_lt_mul_of_pos_left (show 1-s < 1-r by linarith only [hrs]) θ.b_pos)
  have hB : θ.B q r < θ.B q s := by
    rw [B, B, div_lt_div_iff₀ (add_pos hx (θ.Y_pos hr.2)) (add_pos hx (θ.Y_pos hs.2))]
    linarith only [mul_pos (mul_pos (sub_pos.mpr hvw) hx) hy]
  have hβ : 0 < (β : ℝ) := hb
  have lt := Real.sigmoid_strictMono (mul_lt_mul_of_pos_left
    (show θ.u - θ.B q s < θ.u - θ.B q r by linarith only [hB]) hβ)
  change Real.sigmoid (β * (θ.u - θ.B q s)) - q <
    Real.sigmoid (β * (θ.u - θ.B q r)) - q
  linarith only [lt]

/-- On a vertical tangent, the derivative of horizontal velocity is the
vertical velocity multiplied by a strictly negative number. -/
theorem vertical_turn (hvw : θ.w < θ.v) (hb : 0 < β)
    {p : ℝ → ℝ × ℝ} (hm : p 0 ∈ Square)
    (hd : HasDerivAt p (θ.field β (p 0)) 0) (hz : (θ.field β (p 0)).1 = 0) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => (θ.field β (p t)).1)
      (d * (θ.field β (p 0)).2) 0 := by
  let q (t : ℝ) := (p t).1
  let r (t : ℝ) := (p t).2
  let g := (θ.field β (p 0)).2
  have hq : HasDerivAt q 0 0 := by
    have H := hasFDerivAt_fst.comp_hasDerivAt 0 hd
    change HasDerivAt q ((θ.field β (p 0)).1) 0 at H
    rw [hz] at H
    exact H
  have hr : HasDerivAt r g 0 := by
    have H := hasFDerivAt_snd.comp_hasDerivAt 0 hd
    exact H
  have hX : HasDerivAt (fun t => θ.X (q t)) 0 0 := by
    have H := (hq.const_sub 1).const_mul θ.a
    rw [neg_zero, mul_zero] at H
    exact H
  have hY : HasDerivAt (fun t => θ.Y (r t)) (θ.b * -g) 0 :=
    (hr.const_sub 1).const_mul θ.b
  have hx : 0 < θ.X (q 0) := θ.X_pos hm.1.2
  have hn : 0 < θ.X (q 0) + θ.Y (r 0) := add_pos hx (θ.Y_pos hm.2.2)
  let m := θ.b * (θ.v - θ.w) * θ.X (q 0) / (θ.X (q 0) + θ.Y (r 0)) ^ 2
  have hm' : 0 < m := div_pos (mul_pos (mul_pos θ.b_pos (sub_pos.mpr hvw)) hx)
    (sq_pos_of_pos hn)
  have hB : HasDerivAt (fun t => θ.B (q t) (r t)) (m*g) 0 := by
    have h := ((hX.const_mul θ.v).add (hY.const_mul θ.w)).fun_div (hX.add hY) hn.ne'
    convert h using 1
    · rfl
    dsimp only [m, Pi.add_apply]
    ring
  let s := Real.sigmoid (β * (θ.u - θ.B (q 0) (r 0)))
  have hs : 0 < s * (1-s) := mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  have hβ : 0 < (β : ℝ) := hb
  refine ⟨-(s * (1-s) * β * m), neg_lt_zero.mpr (mul_pos (mul_pos hs hβ) hm'), ?_⟩
  have hsig := (Real.hasDerivAt_sigmoid _).comp 0 ((hB.const_sub θ.u).const_mul (β : ℝ))
  convert hsig.sub hq using 1
  · rfl
  change -(s * (1-s) * β * m) * g = s * (1-s) * (β * -(m*g)) - 0
  ring

variable {S : Type*} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {K : Set (Valuation S × Valuation S)}

/-- No transport of internal chains is required. The projection after
relabeling observes each complete orbit on the original chain set. -/
theorem planar_observation (hvw : θ.w < θ.v) (hb : 0 < β)
    (rel : TableRelabel U θ.tree e) (hK : IsJointChainSet U β K) :
    hK.PlanarObservation (θ.project ∘ TableRelabel.state e) (θ.field β) := by
  let P := θ.project ∘ TableRelabel.state e
  have hk := rel.compact_orbits
    (HasCompactJointOrbits.of_invariant hK.compact hK.domain hK.invariant)
  have hi {z} (hz : z ∈ K) : P z ∈ Square := θ.project_mem hk (mem_image_of_mem _ hz)
  have hd (z) (hz : z ∈ K) (t : ℝ) :
      HasDerivAt (fun s => P (hK.orbit z s)) (θ.field β (P (hK.orbit z t))) t :=
    θ.field_deriv hk (rel.complete_trajectory (hK.orbit_spec hz).2.2)
      (fun s => mem_image_of_mem _ ((hK.orbit_spec hz).2.1 s)) t
  refine ⟨(θ.continuous_project.comp (TableRelabel.state_continuous e)).continuousOn,
    fun _ hz => hi hz, ?_, ?_⟩
  · intro z hz t
    have H := hasFDerivAt_fst.comp_hasDerivAt t (hd z hz t)
    exact H
  intro z hz h0
  have he := (hK.orbit_spec hz).1
  have h := θ.vertical_turn hvw hb (p := fun s => P (hK.orbit z s))
    (hi ((hK.orbit_spec hz).2.1 0)) (hd z hz 0) (by rw [he]; exact h0)
  rw [he] at h
  exact h

end CQL.Cycling.Robust.Θ
