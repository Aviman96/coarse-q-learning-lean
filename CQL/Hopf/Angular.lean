module

public import CQL.Hopf.Band
public import CQL.Hopf.Direction
public import CQL.Math.CompactContinuation
public import CQL.Math.ExtendPeriod
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # The angular system on the full compact annulus -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Persistence
open scoped Topology

theorem band_trap {Y f : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f t) (Icc 0 T) t)
    (hi : Y 0 ∈ band)
    (hl : ∀ t ∈ Icc 0 T, Y t = lower → 0 < f t)
    (hu : ∀ t ∈ Icc 0 T, Y t = upper → f t < 0) : MapsTo Y (Icc 0 T) band := by
  intro t ht
  have hr (q) (hq : q ∈ Ico 0 T) : HasDerivWithinAt Y (f q) (Ici q) q :=
    (hd q (Ico_subset_Icc_self hq)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hq)
  constructor
  · apply neg_le_neg_iff.mp
    refine image_le_of_deriv_right_lt_deriv_boundary (HasDerivWithinAt.continuousOn hd).neg
      (fun q hq => (hr q hq).neg) (B := fun _ => -lower) (neg_le_neg hi.1)
      (fun q => hasDerivAt_const q (-lower)) ?_ ht
    exact fun q hq he => neg_neg_of_pos (hl q (Ico_subset_Icc_self hq) (neg_inj.mp he))
  · exact image_le_of_deriv_right_lt_deriv_boundary (HasDerivWithinAt.continuousOn hd)
      hr (B := fun _ => upper) hi.2 (fun q => hasDerivAt_const q upper)
      (fun q hq => hu q (Ico_subset_Icc_self hq)) ht

def angular (s : ℝ) (x : X) : X := (spin x.1,flow s x.1 x.2)
def restrictR (r : ℝ) : ℝ := projIcc lower upper lower_lt_upper.le r

@[fun_prop] theorem restrictR_cont : Continuous restrictR := by
  unfold restrictR
  fun_prop

theorem restrictR_mem (r : ℝ) : restrictR r ∈ band := (projIcc lower upper lower_lt_upper.le r).2
theorem restrictR_eq {r : ℝ} (hr : r ∈ band) : restrictR r = r := by
  unfold restrictR
  rw [projIcc_of_mem _ hr]

structure Solutions (s : ℝ) (A : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous A.uncurry
  init : ∀ r ∈ band, A r 0 = r
  mem : ∀ r ∈ band, ∀ t ≥ 0, A r t ∈ band
  deriv : ∀ r ∈ band, ∀ t ≥ 0,
    HasDerivWithinAt (A r) (flow s (direction t) (A r t)) (Ici 0) t

namespace Small
variable {s : ℝ} (h : Small s)
include h

theorem angular_smooth (x : X) (hx : x ∈ annulus) : ContDiffAt ℝ 1 (angular s) x := by
  have hl := (h.2 x hx).smoothL.comp (f := fun q : X => (q,s)) x (by fun_prop)
  change ContDiffAt ℝ 1 (fun q : X => (spin q.1,s^2*(L ∘ fun z => (z,s)) q)) x
  exact (show ContDiffAt ℝ 1 (fun q : X => spin q.1) x by unfold spin; fun_prop).prodMk
    (contDiffAt_const.mul hl)

theorem angular_solution : ∃ A, Solutions s A := by
  have hx (x : X) (hx : x ∈ annulus) :
      ∃ γ : ℝ → X, γ 0 = x ∧ Solution annulus (angular s) γ := by
    have trap (T : ℝ) (_hT : 0 ≤ T) (γ : ℝ → X) (h0 : γ 0 = x)
        (hp : IsIntegralCurveOn γ (fun _ => angular s) (Icc 0 T)) :
        MapsTo γ (Icc 0 T) annulus := by
      have hn (t) (ht : t ∈ Icc 0 T) : (γ t).1 ∈ unit := by
        have hd (q) (hq : q ∈ Icc 0 T) : HasDerivWithinAt (fun v => (γ v).1)
            ((1:ℝ) • spin (γ q).1) (Icc 0 T) q := by
          rw [one_smul]
          have he := hasFDerivAt_fst.comp_hasDerivWithinAt q (hp q hq)
          exact he
        have he := energy_constant (c := fun _ => 1) hd ht
        rw [h0] at he
        exact he.trans hx.1
      have hd (q) (hq : q ∈ Icc 0 T) : HasDerivWithinAt (fun v => (γ v).2)
          (flow s (γ q).1 (γ q).2) (Icc 0 T) q := by
        have he := hasFDerivAt_snd.comp_hasDerivWithinAt q (hp q hq)
        exact he
      refine fun t ht => ⟨hn _ ht,band_trap hd (by rw [h0]; exact hx.2) ?_ ?_ ht⟩
      · intro q hq he
        rw [he]
        exact h.at_lower (hn q hq)
      · intro q hq he
        rw [he]
        exact h.at_upper (hn q hq)
    obtain ⟨γ,h0,hp,_⟩ := exists_unique_forward_of_compact (angular s) annulus x
      compact_annulus hx h.angular_smooth trap
    exact ⟨γ,h0,(fun t ht => trap t ht γ h0 (hp.mono Icc_subset_Ici_self)
      (right_mem_Icc.mpr ht)),hp⟩
  choose! γ h₀ hγ using hx
  let Φ (t : ℝ) (x : X) := γ x t
  have hΦ : Forward annulus (angular s) Φ := ⟨h₀,hγ⟩
  let A (r t : ℝ) := (Φ (max t 0) (axis,restrictR r)).2
  have he (r) (hr : r ∈ band) (t) (ht : 0 ≤ t) :
      A r t = (γ (axis,r) t).2 := by simp [A,Φ,max_eq_left ht,restrictR_eq hr]
  have hstart (r) (hr : r ∈ band) : γ (axis,r) 0 = (axis,r) :=
    h₀ (axis,r) ⟨axis_unit,hr⟩
  refine ⟨A,?_,fun r hr => (he r hr 0 le_rfl).trans (congrArg Prod.snd (hstart r hr)),?_,?_⟩
  · refine ((hΦ.continuous compact_annulus h.angular_smooth).comp_continuous
      (f := fun p : ℝ × ℝ => (max p.2 0,(axis,restrictR p.1))) (by fun_prop) ?_).snd
    intro p
    exact ⟨le_max_right _ _,axis_unit,restrictR_mem _⟩
  · intro r hr t ht
    rw [he _ hr _ ht]
    exact ((hγ (axis,r) ⟨axis_unit,hr⟩).mem ht).2
  · intro r hr t ht
    have hd := (hγ (axis,r) ⟨axis_unit,hr⟩).curve
    have hv (q) (hq : 0 ≤ q) : HasDerivWithinAt (fun z => (γ (axis,r) z).1)
        ((1:ℝ) • spin (γ (axis,r) q).1) (Ici 0) q := by
      rw [one_smul]
      have h' := hasFDerivAt_fst.comp_hasDerivWithinAt q (hd q hq)
      exact h'
    have hh := direction_identify (c := fun _ => 1) hv
      (Z := direction) (fun q _ => by rw [one_smul]; exact (direction_deriv q).hasDerivWithinAt)
      (by rw [hstart r hr,direction_zero]) t ht
    rw [← hh,he r hr t ht]
    have h' := hasFDerivAt_snd.comp_hasDerivWithinAt t (hd t ht)
    exact h'.congr_of_mem (fun q hq => he r hr q hq) ht

end Small
end CQL.Cycling.Hopf
