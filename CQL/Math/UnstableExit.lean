module

public import CQL.Math.WeightedEstimate
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# An obstruction to remaining near an equilibrium with a growing mode

After a negative shift every bounded forward path has weighted terminal
values tending to zero. A growing left observation is then bounded solely
by the nonlinear error.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Filter Metric Isolation
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : E} {α r : ℝ} {γ : ℝ → E}

theorem weighted_vanishes (ha : α < 0) (hk : MapsTo γ (Ici 0) (closedBall p r)) :
    Tendsto (weighted α p γ) atTop (𝓝 0) := by
  have he : Tendsto (fun t => Real.exp (α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (f := id) ha).mpr tendsto_id)
  have he' : Tendsto (fun t => Real.exp (α * t) * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const r
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [weighted_norm]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hk ht)) (Real.exp_pos _).le

variable [FiniteDimensional ℝ E]
variable {A : Module.End ℝ E} {δ d C : ℝ} {F : E → E}

theorem Control.obstruction (h : Control A α d C) (ha : α < 0)
    {z : ℂ} (hz : 0 < z.re + α) {L : Obs E} (hL : pull A L = z • L)
    (hr : Remainder F A p δ r) (hd : 0 ≤ δ) (hδ : δ ≤ d)
    (hc : IsIntegralCurveOn γ (fun _ => F) (Ici 0))
    (hk : MapsTo γ (Ici 0) (closedBall p r))
    (hv : L (γ 0 - p) ≠ 0) :
    |z.re + α| * ‖L (γ 0 - p)‖ ≤ ‖L‖ * (δ * (C * dist (γ 0) p)) := by
  let w := weighted α p γ
  have hw : Tendsto w atTop (𝓝 0) := weighted_vanishes ha hk
  have h₁ : 0 < ‖L (w 0)‖ := by rw [show w 0 = γ 0 - p from weighted_zero ..]; exact norm_pos_iff.mpr hv
  have h₂ : 0 < ‖w 0‖ := norm_pos_iff.mpr (fun he => by simp [he] at h₁)
  have hp : Tendsto (fun t => ‖L (w t)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero] using ((L.continuous.tendsto 0).comp hw).norm
  have hq : Tendsto (fun t => ‖w t‖) atTop (𝓝 0) := by simpa only [norm_zero] using hw.norm
  obtain ⟨T,hT,hpT,hqT⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((hp.eventually_lt_const h₁).and (hq.eventually_lt_const h₂))).exists
  have hw' : Window A α (δ * (C * dist (γ 0) p)) T w :=
    (h hr hd hδ hT (hc.mono Icc_subset_Ici_self) (hk.mono_left Icc_subset_Ici_self)
      (fun _ _ _ => hqT.le)).2
  have hb : ∀ s ∈ Icc 0 T, ‖(pull A L - z • L) (w s)‖ ≤ 0 := by simp [hL]
  have hu := mode_bound hw' L z hb (left_mem_Icc.mpr hT) (Or.inr ⟨hz,hpT⟩)
  rw [zero_add,show w 0 = γ 0 - p from weighted_zero ..] at hu
  exact hu

end CQL.LinearStability
