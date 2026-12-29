module

public import CQL.Hopf.Angular
public import CQL.Hopf.Variation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-!
# Periodic orbit and transverse multiplier in the angular equation
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Persistence PlanarReturn
open scoped Topology

structure Branch (s : ℝ) (Y : ℝ → ℝ) : Prop where
  mem : ∀ t, Y t ∈ Ioo lower upper
  periodic : Function.Periodic Y turn
  deriv : ∀ t, HasDerivAt Y (flow s (direction t) (Y t)) t

theorem Branch.cont {s : ℝ} {Y : ℝ → ℝ} (h : Branch s Y) : Continuous Y :=
  continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt

variable {s : ℝ} {A : ℝ → ℝ → ℝ}

theorem Solutions.solution (hA : Solutions s A) {r : ℝ} (hr : r ∈ band) :
    Solution annulus (angular s) (fun t => (direction t,A r t)) :=
  ⟨fun t ht => ⟨direction_unit t,hA.mem r hr t ht⟩,
    fun t ht => (direction_deriv t).hasDerivWithinAt.prodMk (hA.deriv r hr t ht)⟩

theorem Solutions.fixed (hA : Solutions s A) : ∃ r ∈ band, A r turn = r := by
  let f (r : ℝ) := r - A r turn
  have hc : Continuous f := continuous_id.sub (hA.cont.comp (continuous_id.prodMk continuous_const))
  have hl : f lower ≤ 0 := sub_nonpos.mpr
    (hA.mem _ (left_mem_Icc.mpr lower_lt_upper.le) turn turn_pos.le).1
  have hu : 0 ≤ f upper := sub_nonneg.mpr
    (hA.mem _ (right_mem_Icc.mpr lower_lt_upper.le) turn turn_pos.le).2
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc lower_lt_upper.le hc.continuousOn ⟨hl,hu⟩
  exact ⟨r,hr,(sub_eq_zero.mp he).symm⟩

namespace Small
variable (h : Small s)
include h

theorem branch (hA : Solutions s A) :
    ∃ Y, Branch s Y ∧ EqOn Y (A (Y 0)) (Ici 0) := by
  obtain ⟨r,hr,he⟩ := hA.fixed
  have sol := hA.solution hr
  have ret : EqOn (fun t => (direction (t+turn),A r (t+turn)))
      (fun t => (direction t,A r t)) (Ici 0) :=
    (sol.shift turn_pos.le).unique sol compact_annulus h.angular_smooth
      (by rw [direction_period,zero_add,he,hA.init _ hr])
  obtain ⟨Y,hp,hY,hs⟩ := extend_period (u := A r) turn_pos
    (fun t ht => congrArg Prod.snd (ret (show t ∈ Ici (0:ℝ) from ht)))
  have hb (t) : Y t ∈ band := by
    obtain ⟨q,hq,hq'⟩ := hs (mem_range_self t)
    exact hq' ▸ hA.mem r hr q hq.1
  have hd (t) : HasDerivAt Y (flow s (direction t) (Y t)) t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/turn)
    have ht : 0 < t+n • turn := by
      rw [nsmul_eq_mul]
      linarith [(div_lt_iff₀ turn_pos).mp hn]
    have heq : (fun q : ℝ => A r (q+n • turn)) =ᶠ[𝓝 t] Y := by
      have ha : ContinuousAt (fun q : ℝ => q+n • turn) t := by fun_prop
      filter_upwards [ha (lt_mem_nhds ht)] with q hq
      exact (hY (show q+n • turn ∈ Ici (0:ℝ) from le_of_lt hq)).symm.trans
        (by simpa only [nsmul_eq_mul] using hp.nat_mul n q)
    have ht' := ((hA.deriv r hr _ ht.le).hasDerivAt (Ici_mem_nhds ht)).comp_add_const t (n • turn)
    have hn' : direction (t+n • turn) = direction t := by
      simpa only [nsmul_eq_mul] using direction_period.nat_mul n t
    rw [hn', show A r (t+n • turn) = Y t from heq.eq_of_nhds] at ht'
    exact ht'.congr_of_eventuallyEq heq.symm
  have h0 := (hY (show (0:ℝ) ∈ Ici 0 from le_rfl)).trans (hA.init _ hr)
  refine ⟨Y,⟨fun t => ?_,hp,hd⟩,by rw [h0]; exact hY⟩
  constructor
  · refine (hb t).1.lt_of_ne ?_
    intro hlt
    have hm : IsLocalMin Y t := .of_forall fun q => hlt ▸ (hb q).1
    have hzero := hm.hasDerivAt_eq_zero (hd t)
    rw [← hlt] at hzero
    exact (h.at_lower (direction_unit t)).ne hzero.symm
  · refine (hb t).2.lt_of_ne ?_
    intro hgt
    have hm : IsLocalMax Y t := .of_forall fun q => hgt.symm ▸ (hb q).2
    have hzero := hm.hasDerivAt_eq_zero (hd t)
    rw [hgt] at hzero
    exact (h.at_upper (direction_unit t)).ne hzero

theorem multiplier (hA : Solutions s A) {r : ℝ} (hr : r ∈ Ioo lower upper) :
    ∃ μ ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => A x turn) μ r := by
  let d (t x : ℝ) := s^2*dL ((direction t,restrictR x),s)
  have hc : Continuous d.uncurry := by
    rw [continuous_iff_continuousAt]
    intro p
    have hd := dL_cont (h.frame (direction_unit p.1) (restrictR_mem p.2)).smoothL
    have hd' := hd.comp (f := fun q : ℝ × ℝ => ((direction q.1,restrictR q.2),s))
      (x := p) (by fun_prop)
    exact continuousAt_const.mul hd'
  have hf (t) (_ht : 0 ≤ t) (x) (hx : x ∈ band) :
      HasDerivAt (flow s (direction t)) (d t x) x := by
    unfold d
    rw [restrictR_eq hx]
    exact h.flow_deriv (direction_unit t) hx
  refine ⟨_,⟨exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩,
    time_deriv hr turn_pos.le hf hc hA.cont hA.init hA.mem hA.deriv⟩
  have hfun : Continuous (fun t => d t (A r t)) :=
    hc.comp (continuous_id.prodMk (hA.cont.comp (continuous_const.prodMk continuous_id)))
  have hb : (∫ t in (0:ℝ)..turn, d t (A r t)) ≤ ∫ _ in (0:ℝ)..turn, -(s^2) := by
    apply intervalIntegral.integral_mono_on turn_pos.le (hfun.intervalIntegrable _ _)
      intervalIntegrable_const
    intro t _
    have hl := (h.frame (direction_unit t) (restrictR_mem (A r t))).contract
    unfold d
    nlinarith [mul_lt_mul_of_pos_left hl (sq_pos_of_pos h.1)]
  refine hb.trans_lt ?_
  rw [intervalIntegral.integral_const, sub_zero,smul_eq_mul]
  exact mul_neg_of_pos_of_neg turn_pos (neg_neg_of_pos (sq_pos_of_pos h.1))

end Small
end CQL.Cycling.Hopf
