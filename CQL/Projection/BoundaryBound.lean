module

public import CQL.Projection.CutTarget
public import CQL.Projection.SectionCount

/-!
# Counting the graph face by the auxiliary face

At a graph zero the determinant has the selected sign, as it is a
positive multiple of the graph determinant. At a cut zero it is a
positive multiple of a regular cut determinant. The two sets of
zeros are disjoint by construction.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Function
open scoped ContDiff

variable {ι J : Type*} [Fintype ι] {F : Up ι → Space ι} {K : Up ι → ℝ} {s : ℝ} {i : ι}

def enclosed (i : ι) (K : Up ι → ℝ) (F : Up ι → Space ι) :=
  sectionMap (fun x => gate (level i x) (K x)) F

theorem graph_sign (hF : ContDiff ℝ ∞ F) (hK : ContDiff ℝ ∞ K) {z : Up ι}
    (hz : level i z = 0) (hp : 0 < K z) (hj : 0 < s * jac (sectionMap (level i) F) z) :
    0 < s * jac (enclosed i K F) z := by
  rw [enclosed, gate_jac (level_smooth i) hK hF hz hp,mul_left_comm]
  exact mul_pos (Real.smoothTransition.pos_of_pos hp) hj

theorem enclosed_regular (hF : ContDiff ℝ ∞ F) (hK : ContDiff ℝ ∞ K)
    (hc : GoodCut i K F)
    (hj : ∀ z, level i z = 0 → 0 < K z → 0 < s * jac (sectionMap (level i) F) z)
    (z : Up ι) (hz : enclosed i K F z = 0) :
    jac (enclosed i K F) z ≠ 0 ∧
      (¬ 0 < s * jac (enclosed i K F) z →
        sectionMap K F z = 0 ∧ jac (sectionMap K F) z ≠ 0) := by
  obtain ⟨hg,hf⟩ := stack_zero.mp hz
  rcases gate_faces hg (fun hl hk => (hc z hk hf).1 hl) with ⟨hl,hp⟩ | ⟨hk,hp⟩
  · have h := graph_sign hF hK hl hp (hj z hl hp)
    exact ⟨right_ne_zero_of_mul h.ne',fun hn => (hn h).elim⟩
  · have h := (hc z hk hf).2
    refine ⟨?_,fun _ => ⟨stack_zero.mpr ⟨hk,hf⟩,h⟩⟩
    rw [enclosed,gate_second (level_smooth i) hK hF hk hp]
    exact mul_ne_zero (Real.smoothTransition.pos_of_pos hp).ne' h

theorem boundary_bound [Fintype J] {B : ℝ} {N : ℕ} (hs : s = 1 ∨ s = -1)
    (hF : ContDiff ℝ ∞ F) (hK : ContDiff ℝ ∞ K)
    (hc : GoodCut i K F)
    (hj : ∀ z, level i z = 0 → 0 < K z → 0 < s * jac (sectionMap (level i) F) z)
    (hb : 0 ≤ B) (hB : ∀ z, B < ‖z‖ → K z < 0)
    (hN : Bound (sectionMap K F) N) {y : J → Up ι} (hi : Injective y)
    (hy : ∀ j, level i (y j) = 0 ∧ F (y j) = 0 ∧ 0 < K (y j)) :
    Fintype.card J ≤ N := by
  have he : ContDiff ℝ ∞ (enclosed i K F) :=
    stack_smooth (gate_smooth (level_smooth i) hK) hF
  have hn : ∀ z, B < ‖z‖ → enclosed i K F z none < 0 :=
    fun z hz => gate_neg (hB z hz)
  have hr := enclosed_regular hF hK hc hj
  apply compare_faces hs he hb hn (fun z hz => (hr z hz).1) (fun z hz => (hr z hz).2) hN hi
  intro j
  obtain ⟨hl,hf,hp⟩ := hy j
  refine ⟨stack_zero.mpr ⟨?_,hf⟩, graph_sign hF hK hl hp (hj _ hl hp)⟩
  change gate (level i (y j)) (K (y j)) = 0
  rw [hl,gate_zero hp.le]

end CQL.Projection
