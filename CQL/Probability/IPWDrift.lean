module

public import CQL.Probability.IPWPath
import Mathlib.Tactic.Ring

/-!
# The predictable drift and localized noise of the slow recursion

A.9, equation (A.14). The predictable component uses the current
selection probability divided by the pre-choice denominator. The
localized coefficient multiplies the centered choice indicator only.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW

open Set Filter
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
variable (ℓ v₀ : Valuation S) (x : Ω)

def error (k : ℕ) (s : D.ActiveClass) : ℝ :=
  (propensity D.reducedTree β (V D X ℓ v₀ x k) s / denom X ℓ k x s.val - 1) *
    normalizedDrift D.reducedTree β (V D X ℓ v₀ x k) s

def noise (k : ℕ) (s : D.ActiveClass) : ℝ :=
  weight X ℓ k x s.val *
    (indicatedReward X k s.val x - D.physicalRewardMass β (value X ℓ v₀ k x) s.val) -
  weight X ℓ k x s.val * value X ℓ v₀ k x s.val *
    (choiceIndicator X k s.val x - D.physicalPropensity β (value X ℓ v₀ k x) s.val)

theorem decomposition (k : ℕ) :
    V D X ℓ v₀ x (k+1) - V D X ℓ v₀ x k =
      mesh.step k • (normalizedDrift D.reducedTree β (V D X ℓ v₀ x k) +
        error D X β ℓ v₀ x k) + noise D X β ℓ v₀ x k := by
  funext s
  have mass : D.physicalRewardMass β (value X ℓ v₀ k x) s.val =
      assessment D.reducedTree β (V D X ℓ v₀ x k) s *
      D.physicalPropensity β (value X ℓ v₀ k x) s.val := by
    have hh := assessment_mul_propensity D.reducedTree β (V D X ℓ v₀ x k) s
    rw [V, D.propensity_reduce, D.rewardMass_reduce] at hh
    exact hh.symm
  rw [mesh_step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  change value X ℓ v₀ (k+1) x s.val - _ = _
  rw [value_step, noise, mass, error]
  have prop : propensity D.reducedTree β (V D X ℓ v₀ x k) s =
      D.physicalPropensity β (value X ℓ v₀ k x) s.val := by
    rw [V, D.propensity_reduce]; rfl
  rw [prop]
  simp only [normalizedDrift, Pi.sub_apply, V, ObjectiveModel.restrictValuation, indicatedReward,
    weight, denom, div_eq_mul_inv]
  ring

variable {D X β ℓ v₀ x}
namespace Good
variable (h : Good D X β ℓ v₀ x)
include h

theorem error_zero : Tendsto (error D X β ℓ v₀ x) atTop (𝓝 0) := by
  obtain ⟨B, _, hv, ht⟩ := h.bounded_tracking
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Valuation D.ActiveClass) B).exists_bound_of_continuousOn
    (contDiff_normalizedDrift D.reducedTree β).continuous.continuousOn
  apply tendsto_pi_nhds.mpr
  intro s
  have hr := relative_error D.reducedTree β _ hv s _ (ht s)
  change Tendsto (fun k => error D X β ℓ v₀ x k s) atTop (𝓝 0)
  apply squeeze_zero_norm' _ (show Tendsto
    (fun k => ‖propensity D.reducedTree β (V D X ℓ v₀ x k) s /
      denom X ℓ k x s.val - 1‖ * C) atTop (𝓝 0) by
        simpa only [norm_zero, zero_mul, Z, denom, ObjectiveModel.restrictValuation] using hr.norm.mul_const C)
  exact .of_forall fun k => by
    rw [error, norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans
      (hC (V D X ℓ v₀ x k) (by simpa [Metric.mem_closedBall] using hv k))) (norm_nonneg _)

theorem noise_limit :
    ∃ l : Valuation D.ActiveClass, Tendsto
      (fun k s => partialSum (fun j => noise D X β ℓ v₀ x j s) k) atTop (𝓝 l) := by
  obtain ⟨B, hb, _, _⟩ := h.bounded_tracking
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have each (s : D.ActiveClass) : Series (fun j => noise D X β ℓ v₀ x j s) := by
    obtain ⟨_, ⟨a, ha⟩, hl⟩ := h.menu s.val
    obtain ⟨b, hb'⟩ := hl n
    refine ⟨a-b, (ha.sub hb').congr fun k => ?_⟩
    have eq (j : ℕ) : clip n (value X ℓ v₀ j x s.val) = value X ℓ v₀ j x s.val :=
      clip_eq n (((norm_le_pi_norm _ _).trans (hb j)).trans hn.le)
    simp only [noise, partialSum, Finset.sum_sub_distrib, eq]
  choose l hl using each
  exact ⟨l, tendsto_pi_nhds.mpr hl⟩

end Good
end CQL.Probability.IPW
