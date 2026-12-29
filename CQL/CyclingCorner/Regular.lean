module

public import CQL.CyclingCorner.Parametric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith

/-! # Continuation from zero inverse sensitivity in two parameters -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


open scoped ContDiff

def InnerSquare (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Ioo (1/4:ℝ) (3/4) ∧ p.2 ∈ Ioo (1/4:ℝ) (3/4)

theorem InnerSquare.square (h : InnerSquare p) : p ∈ Square :=
  ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩

theorem near_half : ∀ᶠ p in 𝓝 half, InnerSquare p := by
  have he : Ioo (1/4:ℝ) (3/4) ∈ 𝓝 (1/2:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hi : Tendsto id (𝓝 half) (𝓝 half) := tendsto_id
  have hk : ∀ᶠ x in 𝓝 (1/2:ℝ), x ∈ Ioo (1/4:ℝ) (3/4) := he
  exact (hi.fst_nhds.eventually hk).and (hi.snd_nhds.eventually hk)

structure Matched (a p : ℝ × ℝ) : Prop where
  inside : InnerSquare p
  first : (table a.1).B p.1 p.2 = (meansAt a p).1
  second : (table a.1).C p.2 = (meansAt a p).2

theorem continuation :
    ∃ P : ℝ × ℝ → ℝ × ℝ, P 0 = half ∧
      ∀ᶠ a in 𝓝 0, ContDiffAt ℝ 1 P a ∧ Matched a (P a) := by
  have ha := equation_smooth
  have hn : (1:ℕ∞ω) ≠ 0 := by simp
  have hi := equation_vertical
  let P := ha.implicitFunction hn hi
  have hP : P 0 = half := ha.implicitFunction_apply_self hn hi
  have hC : ContDiffAt ℝ 1 P 0 := ha.contDiffAt_implicitFunction hn hi
  refine ⟨P,hP,?_⟩
  have hc : Tendsto P (𝓝 0) (𝓝 half) := hP ▸ hC.continuousAt.tendsto
  have hm : Tendsto (fun a => meansAt a (P a)) (𝓝 0) (𝓝 0) := by
    have hh := means_smooth.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hc)
    rw [means_zero] at hh
    exact hh
  filter_upwards [hC.eventually (by simp),hc.eventually near_half,
    hm.fst_nhds.eventually (gt_mem_nhds (show (0:ℝ × ℝ).1 < 1 by norm_num)),
    hm.snd_nhds.eventually (gt_mem_nhds (show (0:ℝ × ℝ).2 < 3/2 by norm_num)),
    ha.eventually_apply_implicitFunction hn hi] with a hd hp hb hc' he
  have hz : gapEquation (0,half) = 0 := by
    rw [gapEquation,means_zero,recover_zero,sub_self]
  have hv : P a = recover (meansAt a (P a)) := sub_eq_zero.mp (he.trans hz)
  have hs : recover (meansAt a (P a)) ∈ Square := hv ▸ hp.square
  have h₁ := recover_B hs hb a.1
  have h₂ := recover_C hs hc' a.1
  rw [← hv] at h₁ h₂
  exact ⟨hd,hp,h₁,h₂⟩

end Figure
end CQL.Cycling.Robust
