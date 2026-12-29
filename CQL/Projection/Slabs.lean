module

public import CQL.Projection.Coordinates
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-!
# Compact slabs for a projection with empty interior

Around each chosen solution, use two missing levels of its projection
and a large closed ball. On the boundary every other zero must have
strictly larger squared length.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Set Metric
open scoped Topology ContDiff

variable {ι : Type*}

def shadow (i : ι) (f : Space ι → ℝ) : Set ℝ :=
  {t | ∃ x, x i = t ∧ f x = 0}

def NoInterval (P : Set ℝ) : Prop := ∀ l r : ℝ, l < r → ¬ (Ioo l r ⊆ P)

theorem NoInterval.missing {P : Set ℝ} (h : NoInterval P) {l r : ℝ} (hl : l < r) :
    ∃ a ∈ Ioo l r, a ∉ P := by
  by_contra! h'
  exact h l r hl fun _ ha => h' _ ha

variable [Fintype ι] {i : ι} {f : Space ι → ℝ} {x : Space ι}

theorem sq_smooth : ContDiff ℝ ∞ (sq : Space ι → ℝ) :=
  (Family.squares (e := [])).smooth ()

theorem slab (h : NoInterval (shadow i f)) {U : Set ℝ} (hu : U ∈ 𝓝 (x i)) :
    ∃ K V : Set (Space ι), IsCompact K ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ K ∧
      (∀ y ∈ V, y i ∈ U) ∧ (∀ y ∈ K \ V, f y = 0 → sq x < sq y) := by
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨a,⟨hla,ha⟩,h₁⟩ := h.missing hl
  obtain ⟨b,⟨hb,hbr⟩,h₂⟩ := h.missing hr
  let R := sq x + 1
  have hx := squares_nonneg x
  have hr0 : 0 ≤ R := by unfold R; linarith
  have he : sq x ≤ R^2 := by unfold R; nlinarith [sq_nonneg (sq x)]
  let K := closedBall (0 : Space ι) (R+1) ∩ (fun z => z i) ⁻¹' Icc a b
  let V := ball (0 : Space ι) (R+1) ∩ (fun z => z i) ⁻¹' Ioo a b
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage (continuous_apply i))
  have hv : IsOpen V := isOpen_ball.inter (isOpen_Ioo.preimage (continuous_apply i))
  have hm (y : Space ι) (hy : sq y ≤ sq x) : y ∈ ball (0 : Space ι) (R+1) := by
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (norm_le_of_sq y hr0 (hy.trans he)) (lt_add_one R)
  refine ⟨K,V,hk,hv,⟨hm x le_rfl,ha,hb⟩,?_,?_,?_⟩
  · intro y hy
    exact ⟨ball_subset_closedBall hy.1,Ioo_subset_Icc_self hy.2⟩
  · intro y hy
    exact hs ⟨hla.trans hy.2.1,hy.2.2.trans hbr⟩
  · rintro y ⟨hy,hn⟩ hz
    have ha' : y i ≠ a := fun e => h₁ ⟨y,e,hz⟩
    have hb' : y i ≠ b := fun e => h₂ ⟨y,e,hz⟩
    exact lt_of_not_ge fun he' => hn ⟨hm y he',lt_of_le_of_ne hy.2.1 ha'.symm,
      lt_of_le_of_ne hy.2.2 hb'⟩

end CQL.Projection
