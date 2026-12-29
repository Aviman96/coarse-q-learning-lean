module

public import CQL.Projection.BoundaryBound
public import CQL.Projection.GraphSample

/-!
# Removing one exponential from a bound on regular zeros

The degree comparison is applied separately to each orientation.
The choice of cutting and translation parameters is allowed to
depend on the finite sample. Only the bound must be uniform.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Function
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Up ι → Space ι} {N : ℕ}

def auxiliary (i : ι) (F : Up ι → Space ι) (s : ℝ) (u : Up ι) : Up ι → Up ι :=
  sectionMap (barrier (substitute i F) s (u none)) (fun z => F z - tail u)

theorem signed_bound (i : ι) (hF : ContDiff ℝ ∞ F)
    (hH : ContDiff ℝ ∞ (substitute i F))
    (hN : ∀ s u, Bound (auxiliary i F s u) N)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (t : Finset (Up ι))
    (ht : ∀ z ∈ t, sectionMap (level i) F z = 0 ∧
      jac (sectionMap (level i) F) z ≠ 0 ∧ 0 < s * substitute i F z) :
    t.card ≤ N := by
  obtain ⟨u,hu,⟨y,hi,hy⟩,hc⟩ := cut_target i hF hH s (graph_sample i hF hH s t ht)
  let K := barrier (substitute i F) s (u none)
  let G := fun z => F z - tail u
  have hg : ContDiff ℝ ∞ G := hF.sub contDiff_const
  have hk : ContDiff ℝ ∞ K := barrier_smooth hH _ _
  have hj : ∀ z, level i z = 0 → 0 < K z → 0 < s * jac (sectionMap (level i) G) z := by
    intro z hz hp
    unfold G
    rw [translate_section (level_smooth i) hF,← substitute_eq i hF hz]
    exact barrier_sign hu hp
  rw [← Fintype.card_coe]
  apply boundary_bound hs hg hk hc hj (add_nonneg (inv_nonneg.mpr hu.le) zero_le_one)
    (barrier_far (substitute i F) hs hu) (hN s u) hi
  exact fun j => ⟨(hy j).1,sub_eq_zero.mpr (hy j).2.1,(hy j).2.2⟩

theorem graph_bound (i : ι) (hF : ContDiff ℝ ∞ F)
    (hH : ContDiff ℝ ∞ (substitute i F))
    (hN : ∀ s u, Bound (auxiliary i F s u) N) :
    Bound (F ∘ graph i) (N + N) := by
  classical
  intro t ht
  let U := t.image (graph i)
  have hc : U.card = t.card :=
    Finset.card_image_of_injective t (show LeftInverse tail (graph i) from tail_graph i).injective
  have hr (z : Up ι) (hz : z ∈ U) :
      sectionMap (level i) F z = 0 ∧ jac (sectionMap (level i) F) z ≠ 0 ∧
        substitute i F z ≠ 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hj := graph_regular i hF (ht x hx).2
    exact ⟨stack_zero.mpr ⟨level_graph i x,(ht x hx).1⟩,hj,
      (substitute_eq i hF (level_graph i x)).trans_ne hj⟩
  let p := fun z => 0 < substitute i F z
  rw [← hc,← Finset.card_filter_add_card_filter_not (s := U) p]
  apply Nat.add_le_add
  · apply signed_bound i hF hH hN (s := 1) (.inl rfl)
    intro z hz
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hz
    exact ⟨(hr z hu).1,(hr z hu).2.1, by rw [one_mul]; exact hp⟩
  · apply signed_bound i hF hH hN (s := -1) (.inr rfl)
    intro z hz
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hz
    have hn := lt_of_le_of_ne (le_of_not_gt hp) (hr z hu).2.2
    exact ⟨(hr z hu).1,(hr z hu).2.1, by rw [neg_one_mul]; exact neg_pos.mpr hn⟩

end CQL.Projection
