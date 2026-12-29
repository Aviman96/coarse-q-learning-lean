module

public import CQL.Examples.BalancedLift
public import CQL.Examples.BalancedEigenvalues
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Reduction of the normalized counterexample to the planar equation

December 24, Appendix I.1, physical pp. 149–150, lines 9494–9508 and
9529–9536. The implication from small positive damping isolates the
remaining existence question for nonconstant periodic gaps.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open Filter Set
open scoped Topology

theorem periodic_iff (β : Sensitivity) (hβ : 0 < (β : ℝ)) :
    (∃ v : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β v univ ∧
      (∃ P > (0 : ℝ), Function.Periodic v P) ∧ ∃ t, v t ≠ v 0) ↔
    (∃ z : ℝ → ℝ × ℝ, (∀ t, HasDerivAt z (gapField (z t) - (1 / (β : ℝ)) • z t) t) ∧
      (∃ T > (0 : ℝ), Function.Periodic z T) ∧ ∃ t, z t ≠ z 0) := by
  constructor
  · rintro ⟨v,hv,⟨P,hP,hp⟩,hn⟩
    exact ⟨project β v,((normalized_iff β hβ v).mp hv).1,
      ⟨β*P,mul_pos hβ hP,project_periodic β hβ hp⟩,
      project_nonconstant β hβ hv ⟨P,hP,hp⟩ hn⟩
  · rintro ⟨z,hz,hp,hn⟩
    obtain ⟨v,hv,hp',hn',_⟩ := lift β hβ z hz hp hn
    exact ⟨v,hv,hp',hn'⟩

/-- Two distinct phases persist arbitrarily far along the positive time axis. -/
theorem periodic_no_limit {E : Type*} [TopologicalSpace E] [T2Space E]
    {v : ℝ → E} (per : ∃ P > (0 : ℝ), Function.Periodic v P)
    (hn : ∃ t, v t ≠ v 0) (p : E) : ¬Tendsto v atTop (𝓝 p) := by
  intro hv
  obtain ⟨P,hP,hp⟩ := per
  have he (t : ℝ) : v t = p := by
    have hc : Tendsto (fun n : ℕ => t + n * P) atTop atTop :=
      tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hP)
    have hl : Tendsto (fun _ : ℕ => v t) atTop (𝓝 p) := by
      convert hv.comp hc using 1
      funext n
      exact (hp.nat_mul n t).symm
    exact tendsto_nhds_unique tendsto_const_nhds hl
  obtain ⟨t,ht⟩ := hn
  exact ht ((he t).trans (he 0).symm)

/-- The counterexample conclusion at a fixed positive sensitivity follows
from a nonconstant periodic solution of the explicit gap equation. -/
theorem counterexample_of_gap (β : Sensitivity) (hβ : 0 < (β : ℝ)) (z : ℝ → ℝ × ℝ)
    (hz : ∀ t, HasDerivAt z (gapField (z t) - (1 / (β : ℝ)) • z t) t)
    (per : ∃ T > (0 : ℝ), Function.Periodic z T) (hn : ∃ t, z t ≠ z 0) :
    (∃ v : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β v univ ∧
      (∃ P > (0 : ℝ), Function.Periodic v P) ∧ (∃ t, v t ≠ v 0) ∧
      ∀ p, ¬Tendsto v atTop (𝓝 p)) ∧
    ∀ p, ¬GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn tree β) p := by
  obtain ⟨v,hv,hp,hn',_⟩ := lift β hβ z hz per hn
  refine ⟨⟨v,hv,hp,hn',periodic_no_limit hp hn'⟩,fun p hg => ?_⟩
  exact periodic_no_limit hp hn' p ((hg.2 (v 0) (mem_univ _)).2 v rfl
    (hv.mono (subset_univ (Ici 0))))

/-- For any radius of positive dampings with periodic gaps, the reciprocal
is a sufficient strict lower threshold on finite sensitivity. -/
theorem counterexample_of_small_damping {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε ∈ Ioo (0 : ℝ) δ, ∃ z : ℝ → ℝ × ℝ,
      (∀ t, HasDerivAt z (gapField (z t) - ε • z t) t) ∧
      (∃ T > (0 : ℝ), Function.Periodic z T) ∧ ∃ t, z t ≠ z 0)
    (β : Sensitivity) (hb : 1 / δ < (β : ℝ)) :
    (∃ v : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β v univ ∧
      (∃ P > (0 : ℝ), Function.Periodic v P) ∧ (∃ t, v t ≠ v 0) ∧
      ∀ p, ¬Tendsto v atTop (𝓝 p)) ∧
    ∀ p, ¬GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn tree β) p := by
  have hβ : 0 < (β : ℝ) := (one_div_pos.mpr hδ).trans hb
  have he : 1 / (β : ℝ) < δ := by
    rw [div_lt_iff₀ hβ,mul_comm]
    exact (div_lt_iff₀ hδ).mp hb
  obtain ⟨z,hz,per,hn⟩ := h (1 / β) ⟨one_div_pos.mpr hβ,he⟩
  exact counterexample_of_gap β hβ z hz per hn

end CQL.Examples.BalancedExample
