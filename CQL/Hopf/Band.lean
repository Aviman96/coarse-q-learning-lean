module

public import CQL.Hopf.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An inward and strictly contracting annulus for each small amplitude
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

abbrev lower : ℝ := 3/4
abbrev upper : ℝ := 5/4
abbrev band := Icc lower upper
abbrev square := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

theorem lower_lt_upper : lower < upper := by norm_num [lower,upper]

structure Frame (p : Param) : Prop where
  regular : reg p
  positive : 0 < R p
  monotone : 0 < D p
  slow : 1/2 < S p
  fast : S p < 2
  interior : QR p ∈ square
  smoothS : ContDiffAt ℝ 1 S p
  smoothL : ContDiffAt ℝ 1 L p
  contract : dL p < -1
  push : p.1.2 = lower → 0 < L p
  pull : p.1.2 = upper → L p < 0

def Small (s : ℝ) : Prop := 0 < s ∧ ∀ x ∈ annulus, Frame (x,s)

theorem frame_near (x : X) (hx : x ∈ annulus) : ∀ᶠ p in 𝓝 (x,(0:ℝ)), Frame p := by
  obtain ⟨hs,hl⟩ := zero_smooth x hx
  have reg' : ∀ᶠ p in 𝓝 (x,(0:ℝ)), reg p := by
    have f (g : Pair → ℝ) (hg : Continuous g) :
        ∀ᶠ p : Param in 𝓝 (x,(0:ℝ)), 1-p.2*g (polar p.2 p.1.1 p.1.2) ≠ 0 := by
      have hp := polar_smooth.continuous
      have h : Continuous (fun p : Param => 1-p.2*g (polar p.2 p.1.1 p.1.2)) := by fun_prop
      exact h.continuousAt.eventually_ne (by simp)
    exact (f bLin (by unfold bLin mid; fun_prop)).and (f cLin (by unfold cLin mid; fun_prop))
  have hs0 : S (x,0) = 1 := speed_zero _ _
  have hn : dL (x,0) < -1 := by rw [dL_zero _ hx]; nlinarith [hx.2.1]
  have hi : QR (x,0) ∈ square := by norm_num [QR,toPlane,square]
  have hR : 0 < R (x,0) := by rw [R,radius_zero]; linarith [hx.2.1]
  have hD : 0 < D (x,0) := by simp [D]
  have hL : L (x,0) = 97/27*x.2*(1-x.2^2) := rate_zero hx.1 _
  have hp : ∀ᶠ p in 𝓝 (x,(0:ℝ)), p.1.2 = lower → 0 < L p := by
    by_cases h : x.2 = lower
    · have h' : 0 < L (x,0) := by rw [hL,h]; norm_num [lower]
      exact (hl.continuousAt.eventually (lt_mem_nhds h')).mono fun _ hv _ => hv
    · have H : ContinuousAt (fun p : Param => p.1.2) (x,0) := by fun_prop
      exact (H.eventually_ne h).mono fun _ hv he => (hv he).elim
  have hq : ∀ᶠ p in 𝓝 (x,(0:ℝ)), p.1.2 = upper → L p < 0 := by
    by_cases h : x.2 = upper
    · have h' : L (x,0) < 0 := by rw [hL,h]; norm_num [upper]
      exact (hl.continuousAt.eventually (gt_mem_nhds h')).mono fun _ hv _ => hv
    · have H : ContinuousAt (fun p : Param => p.1.2) (x,0) := by fun_prop
      exact (H.eventually_ne h).mono fun _ hv he => (hv he).elim
  filter_upwards [reg', R_smooth.continuous.continuousAt (lt_mem_nhds hR),
    D_smooth.continuous.continuousAt (lt_mem_nhds hD),
    hs.continuousAt (Ioo_mem_nhds (show 1/2 < S (x,0) by linarith) (show S (x,0) < 2 by linarith)),
    QR_smooth.continuous.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hi),
    hs.eventually (by simp),hl.eventually (by simp),(dL_cont hl) (gt_mem_nhds hn),hp,hq]
    with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨h₁,h₂,h₃,h₄.1,h₄.2,h₅,h₆,h₇,h₈,h₉,h₁₀⟩

theorem eventually_small : ∀ᶠ s in 𝓝[>] (0:ℝ), Small s := by
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ annulus, Frame (x,s) := by
    apply compact_test compact_annulus
    intro x hx
    rw [← nhds_prod_eq]
    exact frame_near x hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with s hs he
  exact ⟨hs,he⟩

namespace Small

variable {s : ℝ} (h : Small s)
include h

theorem frame {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) : Frame ((n,r),s) :=
  h.2 _ ⟨hn,hr⟩

theorem speed_pos {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) :
    0 < speed s n r := lt_trans (by norm_num : (0:ℝ) < 1/2) (h.frame hn hr).slow

theorem at_lower {n : Pair} (hn : n ∈ unit) : 0 < flow s n lower :=
  mul_pos (sq_pos_of_pos h.1) ((h.frame hn (left_mem_Icc.mpr lower_lt_upper.le)).push rfl)

theorem at_upper {n : Pair} (hn : n ∈ unit) : flow s n upper < 0 :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos h.1)
    ((h.frame hn (right_mem_Icc.mpr lower_lt_upper.le)).pull rfl)

theorem flow_deriv {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) :
    HasDerivAt (flow s n) (s^2*dL ((n,r),s)) r :=
  (L_partial (h.frame hn hr).smoothL).const_mul _

theorem decreasing {n : Pair} (hn : n ∈ unit) :
    AntitoneOn (fun r => flow s n r + s^2*r) band := by
  have hd (r) (hr : r ∈ band) :
      HasDerivAt (fun q => flow s n q+s^2*q) (s^2*dL ((n,r),s)+s^2) r := by
    refine ((h.flow_deriv hn hr).add ((hasDerivAt_id' r).const_mul (s^2))).congr_deriv ?_
    rw [mul_one]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_
  intro r hr
  have hl := (h.frame hn (interior_subset hr)).contract
  nlinarith [mul_lt_mul_of_pos_left hl (sq_pos_of_pos h.1)]

theorem radius_mono {n : Pair} (hn : n ∈ unit) :
    StrictMonoOn (radius s n) band := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun r _ => (radius_partial s n r).continuousAt.continuousWithinAt)
    (fun r _ => (radius_partial s n r).hasDerivWithinAt)
    (fun _ hr => (h.frame hn (interior_subset hr)).monotone)

end Small
end CQL.Cycling.Hopf
