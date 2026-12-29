module

public import CQL.Repelling.Lift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The transverse multiplier is strictly larger than one -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

def timeAt (τ : Plane → ℝ) (s x : ℝ) := τ (s,x/s)
def mapAt (τ : Plane → ℝ) (s x : ℝ) := s * endpoint τ (s,x/s)

theorem slice_near (p : Plane) :
    Tendsto (fun r => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

theorem to_axis {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    AnalyticAt ℝ (fun x => (s,x/s)) (s*r) ∧
    (s,(s*r)/s) = (s,r) :=
  ⟨analyticAt_const.prod analyticAt_id.div_const, by rw [mul_div_cancel_left₀ _ hs]⟩

namespace Section
variable {τ : Plane → ℝ} (h : Section τ)
include h

theorem derivative_formula : ∀ᶠ p in 𝓝 base, endpoint τ p = p.2 →
    slope axial p * slope (endpoint τ) p - p.1^2 * slope (drift τ) p = slope axial p := by
  filter_upwards [h.endpoint_regular.eventually_analyticAt,h.drift_regular.eventually_analyticAt,
    h.change_radius.eventually_nhds] with p ha hb he hfix
  have eq : (fun r => axial (p.1,endpoint τ (p.1,r)) - p.1^2 * drift τ (p.1,r)) =ᶠ[𝓝 p.2]
      (fun r => axial (p.1,r)) := (slice_near p).eventually he
  have ha' := has_slope ha
  have hax := has_slope (axial_regular p)
  have heq : endpoint τ (p.1,p.2) = p.2 := hfix
  have hc := hax.comp_of_eq p.2 ha' heq.symm
  have hd := hc.sub ((has_slope hb).const_mul (p.1^2))
  exact hd.unique (hax.congr_of_eventuallyEq eq)

theorem multiplier : ∀ᶠ p in 𝓝 base, 0 < p.1 → endpoint τ p = p.2 →
    1 < slope (endpoint τ) p := by
  filter_upwards [h.derivative_formula,h.monotone_near] with p hf hm hp he
  have ht := mul_pos (sq_pos_of_pos hp) hm.1
  apply lt_of_mul_lt_mul_left _ hm.2.le
  rw [mul_one]
  linarith only [hf he,ht]

theorem local_hit : ∀ᶠ p in 𝓝 base, 0 < p.1 →
    AnalyticAt ℝ (timeAt τ p.1) (p.1*p.2) ∧ AnalyticAt ℝ (mapAt τ p.1) (p.1*p.2) ∧
    HasDerivAt (mapAt τ p.1) (slope (endpoint τ) p) (p.1*p.2) ∧
    ∀ᶠ x in 𝓝 (p.1*p.2), 0 < timeAt τ p.1 x ∧
      Reaches univ (gap (p.1^2)) (line x) (timeAt τ p.1 x) (line (mapAt τ p.1 x)) := by
  filter_upwards [h.regular.eventually_analyticAt,h.endpoint_regular.eventually_analyticAt,
    h.true_hit.eventually_nhds] with p ht ha hh hs
  obtain ⟨hg,he⟩ := to_axis hs.ne' p.2
  refine ⟨ht.comp_of_eq hg he,analyticAt_const.fun_mul (ha.comp_of_eq hg he),?_,?_⟩
  · have hd := (hasDerivAt_id' (p.1*p.2)).div_const p.1
    have hc := (has_slope ha).comp_of_eq (p.1*p.2) hd (mul_div_cancel_left₀ _ hs.ne').symm
    apply (hc.const_mul p.1).congr_deriv
    field_simp
  · have tn : Tendsto (fun x => (p.1,x/p.1)) (𝓝 (p.1*p.2)) (𝓝 p) := by
      have hh' := hg.continuousAt.tendsto
      rw [he] at hh'
      exact hh'
    filter_upwards [tn.eventually hh] with x hx
    simpa only [timeAt,mapAt,mul_div_cancel₀ _ hs.ne'] using hx

end Section
end CQL.Repelling
