module

public import CQL.StableGraph.Equation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith

/-!
# Comparing different convergent tails

Strict differentiability controls the remainder uniformly in both
endpoints. Equal discrepancies eliminate the normal block of the
linear term. Nonexpansion suffices for uniqueness at infinity.
-/

@[expose] public section
noncomputable section
namespace CQL.StableGraph

open Set Filter AnalyticFlow
open scoped Topology

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

variable {B : E × N → E} {x : E}

theorem StepAt.same_normal (h : StepAt B x) :
    ∀ᶠ z in 𝓝 ((x,(0:N)),(x,(0:N))), z.1.2 = z.2.2 →
      ‖B z.1 - B z.2‖ ≤ ‖z.1.1 - z.2.1‖ := by
  let L := fderiv ℝ B (x,0)
  have hn : ‖L ∘L .inl ℝ E N‖ ≤ 1/2 := by
    have hd := h.analytic.differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0:N))
    change ‖fderiv ℝ B (x,0) ∘L .inl ℝ E N‖ ≤ 1/2
    rw [← hd.fderiv]
    apply norm_fderiv_le_of_lip' ℝ (by norm_num)
    simpa only [Function.comp_apply, h.fixed] using h.shrinks
  filter_upwards [h.analytic.hasStrictFDerivAt.isLittleO.bound
    (show (0:ℝ) < 1/2 by norm_num)] with z hz he
  have heq : z.1 - z.2 = (z.1.1 - z.2.1, (0:N)) := by ext <;> simp [he]
  have hnorm : ‖z.1 - z.2‖ = ‖z.1.1 - z.2.1‖ := by
    rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have he' : ‖L (z.1 - z.2)‖ ≤ (1/2:ℝ) * ‖z.1.1 - z.2.1‖ := by
    rw [heq]
    exact (L ∘L .inl ℝ E N).le_of_opNorm_le hn _
  change ‖B z.1 - B z.2 - L (z.1 - z.2)‖ ≤ (1/2:ℝ) * ‖z.1 - z.2‖ at hz
  rw [hnorm] at hz
  have ht := norm_add_le (B z.1 - B z.2 - L (z.1 - z.2)) (L (z.1 - z.2))
  rw [sub_add_cancel] at ht
  linarith only [hz,ht,he']

theorem StepAt.eventual_eq (h : StepAt B x) {u v : ℕ → E × N}
    (hu : Tendsto u atTop (𝓝 (x,0))) (hv : Tendsto v atTop (𝓝 (x,0)))
    (hn : ∀ n, (u n).2 = (v n).2)
    (hu' : ∀ n, (u n).1 = B ((u (n+1)).1, (u n).2))
    (hv' : ∀ n, (v n).1 = B ((v (n+1)).1, (v n).2)) :
    ∀ᶠ n in atTop, u n = v n := by
  let f := fun n => ‖(u n).1 - (v n).1‖
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hu.fst_nhds.sub hv.fst_nhds).norm
  have hm : ∀ᶠ n in atTop, f n ≤ f (n+1) := by
    have ht := tendsto_add_atTop_nat 1
    have hu₂ := ((hu.comp ht).fst_nhds.prodMk_nhds hu.snd_nhds)
    have hv₂ := ((hv.comp ht).fst_nhds.prodMk_nhds hv.snd_nhds)
    filter_upwards [(hu₂.prodMk_nhds hv₂).eventually h.same_normal] with n he
    unfold f
    rw [hu' n,hv' n]
    exact he (hn n)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hm
  filter_upwards [eventually_ge_atTop m] with n hn'
  have hf : f n ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hm k (hn'.trans hk))
  exact Prod.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hf)) (hn n)

end CQL.StableGraph
