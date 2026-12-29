module

public import CQL.Examples.RobustEscapePlane
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projecting the linear part of the sufficient-statistic drift

For the E.2 family, the composition of the share derivative with the
affine plane lift is J+I. Its injectivity follows from the strict
directional estimate on J. This yields a linear left inverse of the
lift that removes the linear coupling of the three transverse errors.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

theorem analyticAt_escapeShares (β : Sensitivity) {z : State} (hz : ∀ i, 0 < z.1 i) :
    AnalyticAt ℝ (escapeShares β) z := by
  have ha (i : Classes) : AnalyticAt ℝ (fun x : State => x.1 i) z :=
    ((ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)).analyticAt z
  have hb (i : Classes) : AnalyticAt ℝ (fun x : State => x.2 i) z :=
    ((ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt z
  have hc (i : Classes) : AnalyticAt ℝ (fun x : State => x.2 i / x.1 i) z :=
    AnalyticAt.fun_div (hb i) (ha i) (hz i).ne'
  unfold escapeShares shares
  simp only [Pi.div_apply]
  fun_prop

/-- An explicit local quadratic remainder. Use the first Taylor
coefficient of the analytic map with one input fixed at the center. -/
theorem escapeShares_remainder (β : Sensitivity) {x : State} (hx : ∀ i, 0 < x.1 i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 x,
      ‖escapeShares β z - escapeShares β x - fderiv ℝ (escapeShares β) x (z-x)‖ ≤
        K * ‖z-x‖^2 := by
  obtain ⟨P, hP⟩ := analyticAt_escapeShares β hx
  obtain ⟨K, hK, h⟩ := hP.isBigO_image_sub_norm_mul_norm_sub.exists_pos
  refine ⟨K, hK, ?_⟩
  have ht : Tendsto (fun z => (z,x)) (𝓝 x) (𝓝 (x,x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h.bound] with z hz
  rw [hP.fderiv_eq]
  change ‖escapeShares β z - escapeShares β x - P 1 (fun _ => z-x)‖ ≤ _
  have hn : ‖(z,x) - (x,x)‖ = ‖z-x‖ := by
    rw [Prod.norm_def]
    simp
  simpa only [hn, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), sq] using hz

namespace Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}

/-- The share derivative R at the lifted state. -/
def escapeDerivative (β : Sensitivity) (p : ℝ × ℝ) : State →L[ℝ] (ℝ × ℝ) :=
  fderiv ℝ (escapeShares β) (θ.escapePoint p)

/-- The projection H in the original two filtered coordinates. -/
def escapeProjection (β : Sensitivity) (p : ℝ × ℝ) : State →L[ℝ] (ℝ × ℝ) :=
  ((θ.escapeDerivative β p).comp θ.escapeLift).inverse.comp (θ.escapeDerivative β p)

theorem field_derivative_escape (β : Sensitivity) (hp : p ∈ Square) :
    fderiv ℝ (θ.field β) p =
      (θ.escapeDerivative β p).comp θ.escapeLift - ContinuousLinearMap.id ℝ _ := by
  have ha := (analyticAt_escapeShares β (θ.escapePoint_mem hp).1.1).hasStrictFDerivAt.hasFDerivAt
  have hd := (ha.comp p (θ.hasFDerivAt_escapePoint p)).sub (hasFDerivAt_id p)
  apply HasFDerivAt.fderiv
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
  change shares β (θ.values q) - q = escapeShares β (θ.escapePoint q) - q
  rw [θ.escapeShares_point β hq]

theorem escape_invertible (hp : θ.field β p = 0)
    (h : FocusBounds (θ.focusMatrix p)) (hβ : (40 : ℝ) ≤ β) :
    ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible := by
  let A := (θ.escapeDerivative β p).comp θ.escapeLift
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hn
    have hs := θ.slope_derivative hp h hβ u
    have he : fderiv ℝ (θ.field β) p u = -u := by
      rw [θ.field_derivative_escape β (θ.mem_of_field_zero hp)]
      change A u - u = -u
      change A u = 0 at hu
      rw [hu, zero_sub]
    rw [he] at hs
    have hneg : energySlope u (-u) = -2 * planarEnergy u := by
      simp [energySlope, planarEnergy]
      ring
    linarith only [hs, hneg, energy_pos hn]
  have hb : Function.Bijective A.toLinearMap := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

theorem escapeProjection_lift (hi : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible)
    (u : ℝ × ℝ) : θ.escapeProjection β p (θ.escapeLift u) = u :=
  hi.inverse_apply_self u

theorem escapeProjection_linear (hp : p ∈ Square)
    (hi : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible) (v : State) :
    fderiv ℝ (θ.field β) p (θ.escapeProjection β p v) =
      θ.escapeDerivative β p v - θ.escapeProjection β p v := by
  rw [θ.field_derivative_escape β hp]
  exact congrArg (· - θ.escapeProjection β p v) (hi.self_apply_inverse (θ.escapeDerivative β p v))

/-- The projected drift has precisely the Taylor error of α. -/
theorem escapeProjection_drift (hp : θ.field β p = 0)
    (hi : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible) (z : State) :
    θ.escapeProjection β p (sufficientDrift θ.tree β z) -
        fderiv ℝ (θ.field β) p (θ.escapeProjection β p (z-θ.escapePoint p)) =
      escapeShares β z - escapeShares β (θ.escapePoint p) -
        θ.escapeDerivative β p (z-θ.escapePoint p) := by
  have he : sufficientDrift θ.tree β z =
      θ.escapeLift (escapeShares β z - p) - (z-θ.escapePoint p) := by
    rw [θ.sufficientDrift_eq, ← θ.escapePoint_sub]
    abel
  rw [he, map_sub, θ.escapeProjection_lift hi,
    θ.escapeProjection_linear (θ.mem_of_field_zero hp) hi, θ.escapeShares_eq hp]
  abel

theorem escapeProjection_remainder (hp : θ.field β p = 0)
    (hi : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (θ.escapePoint p),
      ‖θ.escapeProjection β p (sufficientDrift θ.tree β z) -
        fderiv ℝ (θ.field β) p (θ.escapeProjection β p (z-θ.escapePoint p))‖ ≤
          K * ‖z-θ.escapePoint p‖^2 := by
  obtain ⟨K, hK, h⟩ := escapeShares_remainder β (θ.escapePoint_mem (θ.mem_of_field_zero hp)).1.1
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with z hz
  rw [θ.escapeProjection_drift hp hi]
  exact hz

end Θ

end CQL.Cycling.Robust
