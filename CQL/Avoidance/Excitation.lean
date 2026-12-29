module

public import CQL.Avoidance.Projection
public import CQL.Avoidance.Transverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# A positive local score at an expanding equilibrium

Choose the phase and scale of the expanding complex observation so
that the selected incidence has real gap one. Positivity on that
single incidence persists in an ambient neighborhood.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation Metric
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

def score (T : ReducedTree I) (β : Sensitivity) (L : Obs (Pair I))
    (i : I) (m : Menu T.support) (v : Valuation I) :=
  T.parameters.mass m * logit β v m.val i *
    |(L (outcome i (payoff0 T m.val i) - prediction T β v)).re|

theorem continuous_prediction (T : ReducedTree I) (β : Sensitivity) :
    Continuous (prediction T β) :=
  (contDiff_propensity T β).continuous.prodMk (contDiff_rewardMass T β).continuous

theorem continuous_score (T : ReducedTree I) (β : Sensitivity) (L : Obs (Pair I))
    (i : I) (m : Menu T.support) : Continuous (score T β L i m) :=
  (continuous_const.mul (contDiff_logit β m.val i).continuous).mul
    (Complex.continuous_re.comp (L.continuous.comp
      (continuous_const.sub (continuous_prediction T β)))).abs

variable {T : ReducedTree I} {β : Sensitivity} {v : Valuation I} {z : ℂ}

theorem equilibrium_prediction (hv : IsSVE T β v) :
    prediction T β v = stationary T β v := by
  let p := stationary T β v
  have he : prediction T β (sufficientToJoint p).1 - p = 0 := stationary_zero hv
  have hh : sufficientToJoint p = (v,propensity T β v) :=
    sufficientToJoint_jointToSufficient (stationary_pos T β v)
  rw [hh] at he
  exact sub_eq_zero.mp he

theorem local_score (hv : IsSVE T β v)
    (hz : z ∈ (normalizedJacobian T β v).charpoly.aroots ℂ) (hr : 0 < z.re) :
    ∃ (L : Obs (Pair I)) (i : I) (m : Menu T.support) (b r : ℝ),
      L ≠ 0 ∧ i ∈ m.val ∧ 0 < b ∧ 0 < r ∧
      (∀ w, L (fderiv ℝ (sufficientDrift T β) (stationary T β v) w) = z * L w) ∧
      ∀ w : Pair I, dist w (stationary T β v) < r → b ≤ score T β L i m (w.2/w.1) := by
  obtain ⟨l,hl,he⟩ := sufficient_observation hv hz
  let p := stationary T β v
  have hd := (stationary_smooth T β v).differentiableAt (by simp)
  obtain ⟨i,m,hi,hu⟩ := distinguishes hd hl hr he
  let w := outcome i (payoff0 T m.val i)
  have hc : l (w-p) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hu
  let L : Obs (Pair I) := (l (w-p))⁻¹ • l
  have hn : L (w-p) = 1 := inv_mul_cancel₀ hc
  have hs : 0 < score T β L i m v := by
    rw [score,equilibrium_prediction hv,hn,Complex.one_re,abs_one,mul_one]
    exact mul_pos (T.parameters.mass_pos _) ((logit_pos_iff _ _ _ _).mpr hi)
  have hh : sufficientToJoint p = (v,propensity T β v) :=
    sufficientToJoint_jointToSufficient (stationary_pos T β v)
  have hx : ContinuousAt (fun y : Pair I => score T β L i m (sufficientToJoint y).1) p :=
    (continuous_score T β L i m).continuousAt.comp
      (differentiableAt_sufficientToJoint (stationary_pos T β v)).continuousAt.fst
  have hb : score T β L i m v/2 < score T β L i m (sufficientToJoint p).1 := by
    rw [hh]
    exact half_lt_self hs
  obtain ⟨r,hR,hb'⟩ := Metric.eventually_nhds_iff.mp (hx.eventually (lt_mem_nhds hb))
  refine ⟨L,i,m,_,r,?_,hi,half_pos hs,hR,?_,fun y hy => (hb' hy).le⟩
  · intro hn'
    simp [hn'] at hn
  · intro y
    simp only [L,smul_apply,smul_eq_mul,he]
    ring

end CQL.Avoidance
