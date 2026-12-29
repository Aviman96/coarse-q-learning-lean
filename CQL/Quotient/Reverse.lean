module

public import CQL.Quotient.NonlinearSource
public import CQL.Dynamics.ExponentialStability
import CQL.Math.CompactContinuation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Exponential stability in reversed time at a planar source

December 24, E.5, p. 102, lines 5713–5715 and 5757–5765. The same
quadratic sublevel that excludes forward limits supplies a compact
trapping region and local exponential attraction in reversed time.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.PlanarSource.Repeller

variable {F : Plane → Plane} {p : Plane} {γ : ℝ → Plane} {t : ℝ}

private theorem reverse_segment
    (hγ : IsIntegralCurveOn γ (fun _ => -F) (Icc 0 t)) :
    IsIntegralCurveOn (fun u => γ (-u)) (fun _ => F) (Icc (-t) 0) := by
  have hm : MapsTo (fun u : ℝ => -u) (Icc (-t) 0) (Icc 0 t) :=
    fun u hu => ⟨neg_nonneg.mpr hu.2, neg_le.mp hu.1⟩
  intro u hu
  have hd := HasDerivWithinAt.scomp u (hγ _ (hm hu))
    (hasDerivAt_neg' u).hasDerivWithinAt hm
  simpa only [neg_one_smul, Pi.neg_apply, neg_neg, Function.comp_def] using hd

variable (R : Repeller F p)

theorem reverse_estimate (ht : 0 ≤ t) (hγ : IsIntegralCurveOn γ (fun _ => -F) (Icc 0 t))
    (h₀ : R.P.value (γ 0-p) < R.ε) :
    R.P.value (γ t-p) ≤ Real.exp (-(R.P.rate * t)) * R.P.value (γ 0-p) := by
  have hg := R.backward_bound (neg_nonpos.mpr ht)
    (reverse_segment hγ) (by simpa using h₀)
  rw [Real.exp_neg, ← div_eq_inv_mul]
  apply (le_div_iff₀' (Real.exp_pos _)).mpr
  simpa using hg

theorem reverse_stays (hγ : IsIntegralCurveOn γ (fun _ => -F) (Icc 0 t))
    (h₀ : R.P.value (γ 0-p) < R.ε) :
    MapsTo γ (Icc 0 t) {q | R.P.value (q-p) ≤ R.ε} := by
  intro x hx
  have hg := R.reverse_estimate hx.1 (hγ.mono (Icc_subset_Icc_right hx.2)) h₀
  have hp := (mul_nonneg R.P.det_pos.le (sq_nonneg _)).trans (R.P.lower (γ 0-p))
  exact hg.trans ((mul_le_of_le_one_left hp
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg R.P.rate_pos.le hx.1)))).trans h₀.le)

theorem compact : IsCompact {q | R.P.value (q-p) ≤ R.ε} := by
  refine (isCompact_closedBall p (Real.sqrt (R.ε / R.P.d))).of_isClosed_subset
    (isClosed_le (R.P.continuous_value.comp (continuous_id.sub continuous_const))
      continuous_const) ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' R.P.det_pos).mpr ((R.P.lower _).trans hq))

include R in
theorem reverse_stable (hF : AnalyticOnNhd ℝ F univ) :
    LocallyExponentiallyStable univ
      (fun γ I => IsIntegralCurveOn γ (fun _ => -F) I) p := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp R.neighborhood
  have hc := div_pos (mul_pos zero_lt_two R.P.size_pos) R.P.det_pos
  refine ⟨δ, hδ, Real.sqrt _, Real.sqrt_pos.mpr hc, R.P.rate / 2, half_pos R.P.rate_pos, ?_⟩
  intro q _ hq
  have he : R.P.value (q-p) < R.ε := hsmall hq
  obtain ⟨γ,h₀,hγ,_⟩ := exists_unique_forward_of_compact (-F) _ q R.compact he.le
    (fun x _ => (hF x trivial).neg.contDiffAt)
    (fun _ _ η hη hder => R.reverse_stays hder (by rwa [hη]))
  refine ⟨⟨γ,h₀,hγ⟩, ?_⟩
  intro η hη hder t ht
  have hg := R.reverse_estimate ht (hder.mono Icc_subset_Ici_self) (by rwa [hη])
  rw [hη] at hg
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hex : Real.exp (-(R.P.rate / 2 * t))^2 = Real.exp (-(R.P.rate * t)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hex, Real.sq_sqrt hc.le]
  apply le_of_mul_le_mul_left _ R.P.det_pos
  refine (R.P.lower _).trans (hg.trans ((mul_le_mul_of_nonneg_left (R.P.upper _)
    (Real.exp_pos _).le).trans_eq ?_))
  field_simp [R.P.det_pos.ne']

end CQL.PlanarSource.Repeller
