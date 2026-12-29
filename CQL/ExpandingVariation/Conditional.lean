module

public import CQL.Probability.SelectedRewardMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A deterministic uniform tail over all dates and histories -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Probability MeasureTheory Set Filter
open scoped Topology

def truncated (b u : ℝ) : ℝ := if b < u then u^2 else 0

theorem truncated_nonneg (b u : ℝ) : 0 ≤ truncated b u := by
  unfold truncated
  split <;> positivity

theorem truncated_bound (b u : ℝ) : truncated b u ≤ u^2 := by
  unfold truncated
  split
  · exact le_rfl
  · exact sq_nonneg u

theorem truncated_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (b : ℝ) :
    truncated b u ≤ truncated b v := by
  by_cases hb : b < u
  · simp only [truncated,ite_eq_left hb,ite_eq_left (hb.trans_le h)]
    exact pow_le_pow_left₀ hu h 2
  · rw [truncated,ite_eq_right hb]
    exact truncated_nonneg _ _

theorem truncated_anti (u : ℝ) : Antitone fun b => truncated b u := by
  intro b c h
  change truncated c u ≤ truncated b u
  by_cases hc : c < u
  · simp only [truncated,ite_eq_left hc,ite_eq_left (h.trans_lt hc),le_refl]
  · rw [truncated,ite_eq_right hc]
    exact truncated_nonneg _ _

theorem truncated_measurable (b : ℝ) : Measurable (truncated b) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const 2) measurable_const

def test (d b r : ℝ) : ℝ := truncated b (d+|r|)

theorem measurable_test (d b : ℝ) : Measurable (test d b) :=
  (truncated_measurable b).comp (measurable_const.add continuous_abs.measurable)

variable {A S : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
    {D : ObjectiveModel A S} {R : RewardLaws A} {M₂ : ℝ}

def tail (R : RewardLaws A) (d b : ℝ) := ∑ a, ∫ r, test d b r ∂R.law a

omit [DecidableEq A] in
theorem tail_nonneg (R : RewardLaws A) (d b : ℝ) : 0 ≤ tail R d b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => truncated_nonneg _ _

variable (hm : RewardMoments D R M₂)
include hm

theorem integrable_bound (a : A) (d : ℝ) :
    Integrable (fun r : ℝ => (d + |r|)^2) (R.law a) := by
  let := R.probability a
  have hp : MemLp (fun r : ℝ => r) 2 (R.law a) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (hm.squareIntegrable a)
  exact ((memLp_const d).add hp.abs).integrable_sq

theorem integrable_test (a : A) (d b : ℝ) :
    Integrable (test d b) (R.law a) :=
  (integrable_bound hm a d).mono_nonneg (measurable_test d b).aestronglyMeasurable
    (ae_of_all _ fun _ => truncated_nonneg _ _) (ae_of_all _ fun _ => truncated_bound _ _)

theorem decreasing (d : ℝ) : Antitone (tail R d) := by
  intro b c h
  exact Finset.sum_le_sum fun a _ => integral_mono (integrable_test hm a d c)
    (integrable_test hm a d b) (fun r => truncated_anti (d+|r|) h)

theorem vanishing (d : ℝ) : Tendsto (tail R d) atTop (𝓝 0) := by
  have hh (a : A) : Tendsto (fun b => ∫ r, test d b r ∂R.law a) atTop (𝓝 0) := by
    have hu := tendsto_integral_filter_of_dominated_convergence
      (μ := R.law a) (l := atTop) (F := test d) (f := fun _ => (0:ℝ))
      (fun r => (d+|r|)^2)
      (Eventually.of_forall fun b => (measurable_test d b).aestronglyMeasurable)
      (Eventually.of_forall fun b => ae_of_all _ fun r => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ test d b r from truncated_nonneg ..)]
        exact truncated_bound _ _)
      (integrable_bound hm a d)
      (ae_of_all _ fun r => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (d+|r|)] with b hb
        exact (ite_eq_right (not_lt.mpr hb)).symm))
    simpa using hu
  unfold tail
  simpa using tendsto_finsetSum Finset.univ (fun a _ => hh a)

end CQL.ExpandingVariation
