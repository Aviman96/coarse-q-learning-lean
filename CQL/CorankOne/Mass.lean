module

public import CQL.CorankOne.Constants
import Mathlib.Tactic.Ring

/-! # A two-sided probability line through the original distribution -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter FoldIndex
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (a : Menu T.support → ℝ)

def centered (m : Menu T.support) : ℝ :=
  a m - ∑ w, T.parameters.mass w * a w

def weights (t : ℝ) (m : Menu T.support) : ℝ :=
  T.parameters.mass m * (1 + t * centered T a m)

theorem weights_sum (t : ℝ) : ∑ m, weights T a t m = 1 := by
  have hc : ∑ m, T.parameters.mass m * centered T a m = 0 := by
    simp only [centered,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,T.parameters.sum_mass,
      one_mul,sub_self]
  calc
    _ = ∑ m, (T.parameters.mass m + t * (T.parameters.mass m * centered T a m)) := by
      exact Finset.sum_congr rfl fun m _ => by unfold weights; ring
    _ = 1 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hc,mul_zero,add_zero,T.parameters.sum_mass]

theorem weights_zero : weights T a 0 = T.parameters.mass := by
  funext m
  simp [weights]

theorem weights_continuous : Continuous (weights T a) :=
  continuous_pi fun _ => continuous_const.mul (continuous_const.add
    (continuous_id.mul continuous_const))

theorem weights_positive : ∀ᶠ t in 𝓝 (0:ℝ), ∀ m, 0 < weights T a t m := by
  apply eventually_all.mpr
  intro m
  exact (continuous_apply m |>.comp (weights_continuous T a)).continuousAt.eventually
    (lt_mem_nhds (by simpa only [Function.comp_apply,weights_zero] using T.parameters.mass_pos m))

def massPath (t : ℝ) : PositiveSimplex (Menu T.support) :=
  if h : ∀ m, 0 < weights T a t m then ⟨weights T a t,h,weights_sum T a t⟩ else mass T

theorem massPath_near :
    ∀ᶠ t in 𝓝 (0:ℝ), (massPath T a t).val = weights T a t := by
  filter_upwards [weights_positive T a] with t ht
  rw [massPath,dite_eq_left ht]

theorem massPath_tendsto : Tendsto (massPath T a) (𝓝 0) (𝓝 (mass T)) := by
  apply tendsto_subtype_rng.mpr
  have ht := (weights_continuous T a).tendsto 0
  rw [weights_zero] at ht
  exact ht.congr' ((massPath_near T a).mono fun _ he => he.symm)

end CQL.CorankOne
