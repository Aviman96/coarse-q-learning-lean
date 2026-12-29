module

public import CQL.Repelling.Crossing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix I, subcritical Hopf in the balanced gap field

The radial identity is integrated as an extra component of an analytic
ODE. Two scalar implicit equations determine the positive return time
and the radius. The instability is transverse to the periodic orbit of
the **gap** field. The third, stable, coordinate is treated by a
separate unique periodic lift.
-/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

/-- All directions, in the coordinates `u = X`, `w = -X/3+16Y/21`. The
quadratic and cubic polynomials display the symmetric derivatives, with
the corresponding binomial coefficients. -/
theorem jets (ε u w : ℝ) :
    let f := fun s => (rotated ε (u,w) s).1
    let g := fun s => (rotated ε (u,w) s).2
    iteratedDeriv 2 f 0 = 11/576*u^2 + 2*(11/1728)*u*w - 53/5184*w^2 ∧
    iteratedDeriv 2 g 0 = -25/1728*u^2 - 2*(23/576)*u*w - 5/1728*w^2 ∧
    iteratedDeriv 3 f 0 = -7/3072*u^3 - 3*(119/9216)*u^2*w -
      3*(757/82944)*u*w^2 + 10811/248832*w^3 ∧
    iteratedDeriv 3 g 0 = 103/27648*u^3 + 3*(77/3072)*u^2*w +
      3*(95/27648)*u*w^2 - 145/82944*w^3 := by
  obtain ⟨_,h₂,h₃⟩ := rotated_derivatives ε (u,w)
  simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,quad,cube] at h₂ h₃
  dsimp only
  rw [h₂.1,h₂.2,h₃.1,h₃.2]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem coefficient :
    (-7/3072 - 757/82944 + 77/3072 - 145/82944)/16 +
      ((11/1728)*(11/576 - 53/5184) - (-23/576)*(-25/1728 - 5/1728)
        - (11/576)*(-25/1728) + (-53/5184)*(-5/1728))/(16*(1/18)) =
      (247/663552:ℝ) ∧ (0:ℝ) < 247/663552 := by norm_num

/-- A common branch for all sufficiently small positive damping values.
Its whole image shrinks to zero. -/
theorem branch : ∃ r : ℝ → ℝ, ∃ t : ℝ → ℝ,
    Tendsto r (𝓝[>] 0) (𝓝 r₀) ∧ Tendsto t (𝓝[>] 0) (𝓝 period) ∧
    ∀ δ > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), Orbit ε (√ε*r ε) (t ε) ∧
      ∀ u, ‖solutionAt ε (√ε*r ε) u‖ < δ := by
  obtain ⟨τ,r,h⟩ := family_exists
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sqrt_pos_of_pos hx
  have hr := h.regular_r.continuousAt.tendsto
  rw [h.center] at hr
  refine ⟨fun ε => r (√ε),fun ε => τ (√ε,r (√ε)),hr.comp (hs.mono_right nhdsWithin_le_nhds),
    h.period_limit.comp (hs.mono_right nhdsWithin_le_nhds),fun δ hd => ?_⟩
  filter_upwards [hs.eventually (h.small hd),self_mem_nhdsWithin] with ε he hp
  simpa only [sq_sqrt (le_of_lt (show 0 < ε from hp))] using he

theorem small_damping (δ : ℝ) (hd : 0 < δ) :
    ∃ b > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) b, ∃ x t, Orbit ε x t ∧
      ∀ u, ‖solutionAt ε x u‖ < δ := by
  obtain ⟨r,t,_,_,h⟩ := branch
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h δ hd)
  exact ⟨b,hb,fun ε he => ⟨√ε*r ε,t ε,hh he⟩⟩

/-- The gap and physical time coordinates are related by τ = β t.
The lift is unique among periodic lifts, even with other periods. -/
theorem finite_sensitivity (δ : ℝ) (hd : 0 < δ) :
    ∃ B > (0:ℝ), ∀ β : Sensitivity, B < (β:ℝ) →
      ∃ (x T : ℝ) (v : ℝ → Valuation (Fin 3)),
        Orbit (1 / (β:ℝ)) x T ∧ (∀ t, ‖solutionAt (1 / (β:ℝ)) x t‖ < δ) ∧
        IsNormalizedTrajectoryOn tree β v univ ∧
        project β v = solutionAt (1 / (β:ℝ)) x ∧ Function.Periodic v (T / (β:ℝ)) ∧
        (∃ t, v t ≠ v 0) ∧ (∀ p, ¬ Tendsto v atTop (𝓝 p)) ∧
        ∀ u : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β u univ →
          project β u = solutionAt (1 / (β:ℝ)) x →
          (∃ P > (0:ℝ), Function.Periodic u P) → u = v := by
  obtain ⟨b,hb,h⟩ := small_damping δ hd
  refine ⟨1/b,one_div_pos.mpr hb,fun β he => ?_⟩
  have hp := (one_div_pos.mpr hb).trans he
  have ht : 1 / (β:ℝ) < b := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hb).mp he
  obtain ⟨x,T,ho,hs⟩ := h (1 / β) ⟨one_div_pos.mpr hp,ht⟩
  obtain ⟨v,hv,hz,hper,hu⟩ :=
    unique_lift β hp _ ho.equation ho.positive ho.periodic
  have hn : ∃ t, v t ≠ v 0 := by
    obtain ⟨q,hq⟩ := ho.nonconstant
    refine ⟨q / β,fun heq => hq ?_⟩
    rw [← hz,project,project,zero_div,heq]
  exact ⟨x,T,v,ho,hs,hv,hz,hper,hn,periodic_no_limit ⟨_,div_pos ho.positive hp,hper⟩ hn,hu⟩

end CQL.Repelling
