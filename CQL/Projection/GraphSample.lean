module

public import CQL.Projection.Barrier
public import CQL.Projection.GraphJacobian

/-!
# Preserving a finite set of signed graph intersections

The regular intersections admit disjoint neighborhoods in which the
sign is fixed. The same small target translation and positive cutting
parameter work at every member of the finite sample.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Function Set
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {F : Up ι → Space ι} {H : Up ι → ℝ}

theorem graph_sample (i : ι) (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (s : ℝ) (t : Finset (Up ι))
    (ht : ∀ z ∈ t, sectionMap (level i) F z = 0 ∧
      jac (sectionMap (level i) F) z ≠ 0 ∧ 0 < s * H z) :
    ∀ᶠ u : Up ι in 𝓝 0, ∃ y : ↥t → Up ι, Injective y ∧
      ∀ j, level i (y j) = 0 ∧ F (y j) = tail u ∧ 0 < barrier H s (u none) (y j) := by
  classical
  let G := sectionMap (level i) F
  have hg : ContDiff ℝ ∞ G := stack_smooth (level_smooth i) hF
  obtain ⟨U,hu,hd⟩ := t.finite_toSet.t2_separation
  have hh (j : ↥t) :
      ∀ᶠ u : Up ι in 𝓝 0, ∃ z ∈ U j.val,
        level i z = 0 ∧ F z = tail u ∧ 0 < barrier H s (u none) z := by
    obtain ⟨hz,hr,hp⟩ := ht j.val j.property
    have hrp : 0 < ratio H s j.val := div_pos hp (cutWeight_pos H j.val)
    obtain ⟨δ,hd0,hd'⟩ := exists_between hrp
    let V := U j.val ∩ {z | δ < ratio H s z}
    have hv : V ∈ 𝓝 j.val := inter_mem ((hu j).2.mem_nhds (hu j).1)
      ((ratio_smooth hH s).continuous.continuousAt.eventually (lt_mem_nhds hd'))
    have hl := local_image hg ((jac_iff _ _).mp hr) hv
    change G j.val = 0 at hz
    rw [hz] at hl
    have hc : Continuous (fun u : Up ι => stack 0 (tail u)) :=
      (stack_smooth contDiff_const tail_smooth).continuous
    have he : (fun u : Up ι => stack 0 (tail u)) 0 = 0 := stack_zero.mpr ⟨rfl,rfl⟩
    have hi : ∀ᶠ u : Up ι in 𝓝 0, stack 0 (tail u) ∈ G '' V :=
      hc.continuousAt.eventually (he.symm ▸ hl : G '' V ∈ 𝓝 ((fun u => stack 0 (tail u)) 0))
    have hj : ∀ᶠ u : Up ι in 𝓝 0, u none < δ :=
      (continuous_apply none).continuousAt.eventually (gt_mem_nhds hd0)
    filter_upwards [hi,hj] with u ha hb
    obtain ⟨z,⟨hv',hv''⟩,heq⟩ := ha
    obtain ⟨hz',hf⟩ := stack_inj.mp heq
    exact ⟨z,hv',hz',hf,barrier_pos.mpr (hb.trans hv'')⟩
  filter_upwards [eventually_all.mpr hh] with u h
  choose y hy he using h
  refine ⟨y,?_,he⟩
  intro j k h'
  by_contra hn
  exact Set.disjoint_left.mp (hd j.property k.property (fun e => hn (Subtype.ext e)))
    (hy j) (h'.symm ▸ hy k)

end CQL.Projection
