module

public import CQL.Hopf.Lift
import Mathlib.Tactic.Linarith

/-! # Persistence of the inward boundaries under discrepancy perturbations -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn Metric
open scoped Topology

def cylinder (δ : ℝ) : Set Lift := annulus ×ˢ closedBall 0 δ

theorem compact_cylinder (δ : ℝ) : IsCompact (cylinder δ) :=
  compact_annulus.prod (isCompact_closedBall _ _)

structure Inward (s : ℝ) (z : Lift) : Prop where
  lower_speed : 1/4 < angularSpeed s z
  push : z.1.2 = lower → 0 < radialSpeed s z
  pull : z.1.2 = upper → radialSpeed s z < 0

def Trapping (s δ : ℝ) := 0 < δ ∧ ∀ z ∈ cylinder δ, Inward s z

namespace Small

variable {s : ℝ} (h : Small s)
include h

theorem cartesian_smooth {z : Lift} (hz : z.1 ∈ annulus) :
    ContDiffAt ℝ 1 (cartesian s) z := by
  have hc : ContDiff ℝ 1 (fromVelocity s) := by unfold fromVelocity; fun_prop
  have hd := chartDrift_smooth (beta s) (coords s z)
    (square_subset_chartDomain (h.2 _ hz).interior)
  exact hc.contDiffAt.comp z (hd.comp z (coords_smooth s).contDiffAt).fst

theorem angularSpeed_smooth {z : Lift} (hz : z.1 ∈ annulus) :
    ContDiffAt ℝ 1 (angularSpeed s) z := by
  have hc := h.cartesian_smooth hz
  have hR : ContDiff ℝ 1 (fun z : Lift => radius s z.1.1 z.1.2) :=
    R_smooth.comp (f := fun z : Lift => (z.1,s)) (by fun_prop)
  refine ContDiffAt.div (f := fun u : Lift => tangent u.1.1 (cartesian s u))
    ?_ hR.contDiffAt (h.2 _ hz).positive.ne'
  unfold tangent
  fun_prop

theorem radialSpeed_smooth {z : Lift} (hz : z.1 ∈ annulus) :
    ContDiffAt ℝ 1 (radialSpeed s) z := by
  have hc := h.cartesian_smooth hz
  have ha := h.angularSpeed_smooth hz
  have hD : ContDiff ℝ 1 (fun z : Lift => dr s z.1.1 z.1.2) :=
    D_smooth.comp (f := fun z : Lift => (z.1,s)) (by fun_prop)
  have hd : ContDiff ℝ 1 (fun z : Lift => da s z.1.1 z.1.2) := by
    unfold da db energy u w v radial tangent quad cube a
    fun_prop
  refine ContDiffAt.div (f := fun u : Lift => radial u.1.1 (cartesian s u) -
    angularSpeed s u * da s u.1.1 u.1.2) ?_ hD.contDiffAt (h.2 _ hz).monotone.ne'
  refine ContDiffAt.sub (f := fun u : Lift => radial u.1.1 (cartesian s u)) ?_
    (ha.mul hd.contDiffAt)
  unfold radial
  fun_prop

theorem lifted_smooth {z : Lift} (hz : z.1 ∈ annulus) : ContDiffAt ℝ 1 (lifted s) z := by
  have hd : ContDiffAt ℝ 1 (fun u : Lift => spin u.1.1) z := by unfold spin; fun_prop
  exact (((h.angularSpeed_smooth hz).smul hd).prodMk (h.radialSpeed_smooth hz)).prodMk
    contDiffAt_snd.neg

theorem forcing_cont {z : Lift} (hz : z.1 ∈ annulus) : ContinuousAt (forcing s) z := by
  have hf := (h.angular_smooth _ hz).snd.continuousAt.comp (x := z) continuous_fst.continuousAt
  exact (h.radialSpeed_smooth hz).continuousAt.sub ((h.angularSpeed_smooth hz).continuousAt.mul hf)

theorem eventual_inward {x : X} (hx : x ∈ annulus) :
    ∀ᶠ z in 𝓝 (x,(0:ErrorVector)), Inward s z := by
  have hv : 1/4 < angularSpeed s (x,0) := by
    rw [h.angular_zero hx]
    exact lt_trans (by norm_num : (1:ℝ)/4 < 1/2) (h.2 _ hx).slow
  have hc := (h.angularSpeed_smooth (z := (x,0)) hx).continuousAt
  have hd := (h.radialSpeed_smooth (z := (x,0)) hx).continuousAt
  have hr : ContinuousAt (fun z : Lift => z.1.2) (x,0) := by fun_prop
  have hl : ∀ᶠ z in 𝓝 (x,(0:ErrorVector)), z.1.2 = lower → 0 < radialSpeed s z := by
    by_cases he : x.2 = lower
    · have hp : 0 < radialSpeed s (x,0) := by
        rw [h.radial_zero hx]
        exact mul_pos (h.speed_pos hx.1 hx.2) (by rw [he]; exact h.at_lower hx.1)
      exact (hd.eventually (lt_mem_nhds hp)).mono fun _ hv _ => hv
    · exact (hr.eventually_ne he).mono fun _ hv e => (hv e).elim
  have hu : ∀ᶠ z in 𝓝 (x,(0:ErrorVector)), z.1.2 = upper → radialSpeed s z < 0 := by
    by_cases he : x.2 = upper
    · have hp : radialSpeed s (x,0) < 0 := by
        rw [h.radial_zero hx]
        exact mul_neg_of_pos_of_neg (h.speed_pos hx.1 hx.2) (by rw [he]; exact h.at_upper hx.1)
      exact (hd.eventually (gt_mem_nhds hp)).mono fun _ hv _ => hv
    · exact (hr.eventually_ne he).mono fun _ hv e => (hv e).elim
  filter_upwards [hc (lt_mem_nhds hv),hl,hu] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem trapping : ∃ δ, Trapping s δ := by
  have hu : ∀ᶠ e in 𝓝 (0:ErrorVector), ∀ x ∈ annulus, Inward s (x,e) := by
    apply compact_test compact_annulus
    intro x hx
    rw [← nhds_prod_eq]
    exact h.eventual_inward hx
  obtain ⟨δ,hδ,hl⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨δ/2,half_pos hδ,fun z hz =>
    hl (closedBall_subset_ball (half_lt_self hδ) hz.2) _ hz.1⟩

theorem forcing_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ e in 𝓝 (0:ErrorVector), ∀ x ∈ annulus, |forcing s (x,e)| < ε := by
  apply compact_test compact_annulus
  intro x hx
  rw [← nhds_prod_eq]
  have hv := (h.forcing_cont (z := (x,0)) hx).abs
  exact hv (gt_mem_nhds (by simpa only [h.forcing_zero hx,abs_zero] using he))

end Small
end CQL.Cycling.Hopf
