module

public import CQL.CyclingCorner.Mapping
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-! # The locally attracting fixed point of the two logit targets -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

structure FixedIn (θ : Θ) (β : Sensitivity) (r : ℝ) (p : ℝ × ℝ) : Prop where
  inside : p ∈ ball 0 (r/2)
  interior : p ∈ Square
  fixed : target θ β p = p
  unique : ∀ q ∈ closedBall 0 r, target θ β q = q → q = p
  attracts : ∀ q ∈ closedBall 0 r, Tendsto (fun n : ℕ => (target θ β)^[n] q) atTop (𝓝 p)

theorem SmallOn.has_fixed {δ : ℝ} (h : SmallOn θ β r δ) (hr : 0 < r) :
    ∃ p, FixedIn θ β r p := by
  let f := target θ β
  let D := closedBall (0:ℝ × ℝ) r
  have self : MapsTo f D D := h.maps.mono_right
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  let F := self.restrict f D D
  have hL : LipschitzWith (1/2 : ℝ≥0) F := fun x y => h.contracts x.property y.property
  have hF : ContractingWith (1/2 : ℝ≥0) F := ⟨by norm_num,hL⟩
  have hm (q : ℝ × ℝ) (hq : q ∈ D) := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete self hF hq (edist_ne_top _ _)
  obtain ⟨p,hp,hfix,_⟩ := hm 0 (mem_closedBall_self hr.le)
  have he : f p = p := hfix
  have hu (q : ℝ × ℝ) (hq : q ∈ D) (hh : f q = q) : q = p :=
    congrArg Subtype.val (hF.fixedPoint_unique' (x := ⟨q,hq⟩) (y := ⟨p,hp⟩)
      (Subtype.ext hh) (Subtype.ext he))
  refine ⟨p,he ▸ h.maps hp,?_,he,hu,?_⟩
  · rw [← he]
    exact shares_mem β _
  · intro q hq
    obtain ⟨w,hw,hw',ht,_⟩ := hm q hq
    rw [hu w hw hw'] at ht
    exact ht

theorem FixedIn.closed (h : FixedIn θ β r p) (hr : 0 < r) :
    p ∈ closedBall 0 r :=
  closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall h.inside)

theorem FixedIn.equilibrium (h : FixedIn θ β r p) :
    IsSVE θ.tree β (θ.values p) :=
  θ.sve_of_zero ((θ.field_eq_zero_iff β p).mpr h.fixed)

end Figure
end CQL.Cycling.Robust
