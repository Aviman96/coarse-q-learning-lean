module

public import CQL.CyclingCorner.Rectangle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # The entire closed rectangle contracts at every sufficiently large sensitivity -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

def target (θ : Θ) (β : Sensitivity) := shares β ∘ θ.values

structure SmallOn (θ : Θ) (β : Sensitivity) (r δ : ℝ) : Prop where
  maps : MapsTo (target θ β) (closedBall 0 r) (ball 0 (r/2))
  exponential : ∀ p ∈ closedBall 0 r, ‖target θ β p‖ ≤ Real.exp (-(β*δ))
  derivative : ∀ p ∈ closedBall 0 r, ‖fderiv ℝ (target θ β) p‖ ≤ 1/2
  contracts : LipschitzOnWith (1/2 : ℝ≥0) (target θ β) (closedBall 0 r)
  reverse : ∀ p ∈ closedBall 0 r,
    ‖shareDerivative β (target θ β p)‖ * ‖fderiv ℝ θ.values p‖ ≤ 1/2

theorem Rectangle.shrinks {δ M : ℝ} (h : Rectangle θ r δ M) :
    ∀ᶠ β : Sensitivity in atTop, SmallOn θ β r δ := by
  obtain ⟨hl,hm⟩ := rates h.gap
  have ht := hm.mul_const M
  rw [zero_mul] at ht
  filter_upwards [hl.eventually_lt_const (half_pos h.radius),
    ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with β hs hb
  have he (p : ℝ × ℝ) (hp : p ∈ closedBall 0 r) :
      ‖target θ β p‖ ≤ Real.exp (-(β*δ)) := (h.uniform p hp).1.small β
  have hf (p : ℝ × ℝ) (hp : p ∈ closedBall 0 r) :
      ‖shareDerivative β (target θ β p)‖ * ‖fderiv ℝ θ.values p‖ ≤ 1/2 := by
    obtain ⟨hx,_,hh⟩ := h.uniform p hp
    exact (mul_le_mul_of_nonneg_right (hx.derivative β) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hh ((norm_nonneg _).trans (hx.derivative β))).trans hb.le)
  have hd (p : ℝ × ℝ) (hp : p ∈ closedBall 0 r) :=
    (hasFDerivAt_shares β (θ.values p)).comp p (h.uniform p hp).2.1.hasFDerivAt
  have hn (p : ℝ × ℝ) (hp : p ∈ closedBall 0 r) :
      ‖fderiv ℝ (target θ β) p‖ ≤ 1/2 := by
    rw [target,(hd p hp).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hf p hp)
  refine ⟨fun p hp => ?_,he,hn,?_,hf⟩
  · rw [mem_ball,dist_zero_right]
    exact (he p hp).trans_lt hs
  · exact (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p hp => (hd p hp).differentiableAt) (fun p hp => hn p hp)

end Figure
end CQL.Cycling.Robust
