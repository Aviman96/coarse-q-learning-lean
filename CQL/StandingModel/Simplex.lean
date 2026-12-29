module

public import CQL.Core.ReducedTree
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith

/-! # The positive simplex is exactly the relative interior -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

variable {I : Type*} [Fintype I]

def probabilities (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem point_mass [DecidableEq I] (i : I) : Pi.single i 1 ∈ probabilities I := by
  constructor
  · intro j
    simp [Pi.single_apply]
    split <;> norm_num
  · simp [Pi.single_apply]

def totalOne (I : Type*) [Fintype I] : AffineSubspace ℝ (I → ℝ) where
  carrier := {x | ∑ i, x i = 1}
  smul_vsub_vadd_mem' := by
    intro c x y z hx hy hz
    change ∑ i, x i = 1 at hx
    change ∑ i, y i = 1 at hy
    change ∑ i, z i = 1 at hz
    change ∑ i, (c * (x i - y i) + z i) = 1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hx,hy,hz,
      sub_self,mul_zero,zero_add]

theorem mass_one : affineSpan ℝ (probabilities I) ≤ totalOne I :=
  affineSpan_le.mpr fun _ hx => hx.2

theorem interior_iff (x : I → ℝ) :
    x ∈ intrinsicInterior ℝ (probabilities I) ↔ x ∈ positiveSimplex I := by
  classical
  let L := affineSpan ℝ (probabilities I)
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hh : y.val ∈ probabilities I := (interior_subset (s := (Subtype.val ⁻¹' probabilities I : Set L))) hy
    refine ⟨fun i => ?_,hh.2⟩
    by_contra! h
    have hx : y.val i = 0 := le_antisymm h (hh.1 i)
    let e : I → ℝ := Pi.single i 1
    have he : e ∈ L := subset_affineSpan ℝ _ (point_mass i)
    let g : ℝ → L := fun t => ⟨t • (y.val - e) + y.val,
      L.smul_vsub_vadd_mem t y.property he y.property⟩
    have hc : Continuous g := (continuous_id.smul (continuous_const (y := y.val - e))
      |>.add continuous_const).subtype_mk _
    have hg : g 0 = y := Subtype.ext (by simp [g])
    have ht : Tendsto g (𝓝[>] 0) (𝓝 y) := hg ▸ hc.continuousWithinAt.tendsto
    have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), (g t).val ∈ probabilities I :=
      ht.eventually (mem_interior_iff_mem_nhds.mp hy)
    obtain ⟨t,ht',ht''⟩ := (ha.and (eventually_mem_nhdsWithin)).exists
    have hne := ht'.1 i
    change 0 < t at ht''
    simp [g,e,hx] at hne
    linarith
  intro hx
  have ha : x ∈ probabilities I := ⟨fun i => (hx.1 i).le,hx.2⟩
  let y : L := ⟨x,subset_affineSpan ℝ _ ha⟩
  refine ⟨y,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  have hp : ∀ᶠ z : L in 𝓝 y, ∀ i, 0 < z.val i := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually
      (lt_mem_nhds (hx.1 i))
  filter_upwards [hp] with z hz
  exact ⟨fun i => (hz i).le,mass_one z.property⟩

end CQL.StandingModel
