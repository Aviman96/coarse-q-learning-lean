module

public import CQL.Examples.RobustFocusRepeller
public import CQL.Dynamics.ExponentialStability
public import CQL.Math.CompactContinuation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local exponential stability in reversed time

For E.2(i), the strict sublevel controls the actual reversed vector
field. Compact continuation supplies a global reversed solution for
every close start. All such solutions remain in the physical square
and satisfy the exponential estimate, in the standard stability API.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

/-- Both denominators in (E.18) stay nonzero at every interior point.
Consequently (E.19) is real analytic throughout the physical square. -/
theorem Θ.analyticAt_field (θ : Θ) (β : Sensitivity) {p : ℝ × ℝ} (hp : p ∈ Square) :
    AnalyticAt ℝ (θ.field β) p := by
  have hd := (add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2)).ne'
  have hc := (add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)).ne'
  have hq : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1) p := analyticAt_fst
  have hr : AnalyticAt ℝ (fun x : ℝ × ℝ => x.2) p := analyticAt_snd
  have hB : AnalyticAt ℝ (fun x : ℝ × ℝ => θ.B x.1 x.2) p := by
    unfold B
    apply AnalyticAt.fun_div
    · unfold X Y
      fun_prop
    · unfold X Y
      fun_prop
    · exact hd
  have hC : AnalyticAt ℝ (fun x : ℝ × ℝ => θ.C x.2) p := by
    unfold C
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) hc
  change AnalyticAt ℝ (fun x : ℝ × ℝ =>
    (Real.sigmoid ((β : ℝ) * (θ.u - θ.B x.1 x.2)),
     Real.sigmoid ((β : ℝ) * (θ.C x.2 - θ.B x.1 x.2))) - x) p
  fun_prop

theorem Θ.analyticOnNhd_field (θ : Θ) (β : Sensitivity) :
    AnalyticOnNhd ℝ (θ.field β) Square := fun _ hp => θ.analyticAt_field β hp

namespace RepellingLevel

variable {F : ℝ × ℝ → ℝ × ℝ} {p q : ℝ × ℝ} {ε t : ℝ} {γ : ℝ → ℝ × ℝ}

private theorem reverse_segment
    (hγ : IsIntegralCurveOn γ (fun _ => -F) (Icc 0 t)) :
    IsIntegralCurveOn (fun u => γ (-u)) (fun _ => F) (Icc (-t) 0) := by
  have hm : MapsTo (fun u : ℝ => -u) (Icc (-t) 0) (Icc 0 t) :=
    fun u hu => ⟨neg_nonneg.mpr hu.2, neg_le.mp hu.1⟩
  intro u hu
  have hd := HasDerivWithinAt.scomp u (hγ _ (hm hu))
    (hasDerivAt_neg' u).hasDerivWithinAt hm
  simpa only [neg_one_smul, Pi.neg_apply, neg_neg, Function.comp_def] using hd

variable (h : RepellingLevel F p ε)

include h

theorem reverse_estimate (ht : 0 ≤ t) (hγ : IsIntegralCurveOn γ (fun _ => -F) (Icc 0 t))
    (h₀ : planarEnergy (γ 0-p) < ε) :
    planarEnergy (γ t-p) ≤ Real.exp (-t) * planarEnergy (γ 0-p) := by
  have hg := h.backward_bound (neg_nonpos.mpr ht)
    (γ := fun u => γ (-u)) (reverse_segment hγ) (by simpa using h₀)
  rw [Real.exp_neg, ← div_eq_inv_mul]
  apply (le_div_iff₀' (Real.exp_pos _)).mpr
  simpa using hg

theorem reverse_stays (hγ : IsIntegralCurveOn γ (fun _ => -F) (Icc 0 t))
    (h₀ : planarEnergy (γ 0-p) < ε) :
    MapsTo γ (Icc 0 t) {q | planarEnergy (q-p) ≤ ε} := by
  intro x hx
  have hg := h.reverse_estimate hx.1 (hγ.mono (Icc_subset_Icc_right hx.2)) h₀
  exact hg.trans ((mul_le_of_le_one_left (energy_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1))).trans h₀.le)

theorem reverse_exists_unique (hF : AnalyticOnNhd ℝ F Square) (hq : planarEnergy (q-p) < ε) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧ IsIntegralCurveOn γ (fun _ => -F) (Ici 0) ∧
      MapsTo γ (Ici 0) Square ∧
      ∀ η, η 0 = q → IsIntegralCurveOn η (fun _ => -F) (Ici 0) → EqOn η γ (Ici 0) := by
  obtain ⟨γ, h₀, hγ, hu⟩ := exists_unique_forward_of_compact (-F) _ q h.compact hq.le
    (fun x hx => (hF x (h.inside x hx)).neg.contDiffAt)
    (fun _ _ η hη hder => h.reverse_stays hder (by rwa [hη]))
  refine ⟨γ, h₀, hγ, ?_, hu⟩
  intro t ht
  exact h.inside _ (h.reverse_stays (hγ.mono Icc_subset_Ici_self) (by rwa [h₀])
    (right_mem_Icc.mpr ht))

/-- The factor 3 and rate 1/2 come from the norm comparison and the
unit exponential growth rate of the energy. The neighborhood is local. -/
theorem reverse_exponentiallyStable (hF : AnalyticOnNhd ℝ F Square) :
    LocallyExponentiallyStable Square
      (fun γ I => IsIntegralCurveOn γ (fun _ => -F) I) p := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp h.neighborhood
  refine ⟨δ, hδ, 3, by norm_num, 1/2, by norm_num, ?_⟩
  intro q _ hq
  have he : planarEnergy (q-p) < ε := hsmall hq
  obtain ⟨γ, h₀, hγ, _⟩ := h.reverse_exists_unique hF he
  refine ⟨⟨γ, h₀, hγ⟩, ?_⟩
  intro η hη hder t ht
  have hg := h.reverse_estimate ht (hder.mono Icc_subset_Ici_self) (by rwa [hη])
  rw [hη] at hg
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hex : Real.exp (-(1/2*t))^2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hex]
  linarith only [norm_sq_le_energy (η t-p), hg,
    mul_le_mul_of_nonneg_left (energy_le (q-p)) (Real.exp_pos (-t)).le,
    mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg ‖q-p‖)]

end RepellingLevel

end CQL.Cycling.Robust
