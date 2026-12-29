module

public import CQL.Math.RegularCharts
public import CQL.Math.LocalizedIdentity
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith

/-!
# Localizing the signed Jacobian integral

One target ball works for all inverse charts. Compactness of the
remaining part of a bounded set excludes further contributions,
including when the putative list of roots is empty.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open MeasureTheory Set Metric Filter Function
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {F : Space ι → Space ι}
    {B δ : ℝ} {U : ↥(zeros F) → Set (Space ι)}

theorem small_preimages (hF : Continuous F) (hB : ∀ x, ‖x - F x‖ ≤ B)
    {W : Set (Space ι)} (ho : IsOpen W) (hw : zeros F ⊆ W) :
    ∀ᶠ y in 𝓝 (0 : Space ι), ∀ x, F x = y → x ∈ W := by
  let K := closedBall (0 : Space ι) (1 + B) \ W
  have hc : IsCompact K := (isCompact_closedBall _ _).diff ho
  have hz : (0 : Space ι) ∉ F '' K := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (hw (show x ∈ zeros F from he))
  filter_upwards [(hc.image hF).isClosed.isOpen_compl.mem_nhds hz,
    closedBall_mem_nhds (0 : Space ι) zero_lt_one] with y hy hb
  intro x hx
  by_contra hn
  apply hy
  refine ⟨x, ⟨?_, hn⟩, hx⟩
  rw [mem_closedBall, dist_zero_right] at hb ⊢
  exact (close_to_identity hB x).trans (add_le_add (hx.symm ▸ hb) le_rfl)

theorem common_radius [Finite ↥(zeros F)] (hF : Continuous F)
    (hB : ∀ x, ‖x - F x‖ ≤ B) (hU : ∀ i : ↥(zeros F), Chart F i (U i)) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, closedBall 0 r ⊆ F '' U i) ∧
      ∀ x, F x ∈ closedBall 0 r → x ∈ ⋃ i, U i := by
  have he : ∀ᶠ y in 𝓝 (0 : Space ι), ∀ i, y ∈ F '' U i :=
    eventually_all.mpr fun i => (hU i).target
  have hx : zeros F ⊆ ⋃ i, U i := fun x h =>
    mem_iUnion.mpr ⟨⟨x, h⟩, (hU ⟨x, h⟩).mem⟩
  have hs := small_preimages hF hB (isOpen_iUnion fun i => (hU i).isOpen) hx
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (he.and hs)
  exact ⟨r, hr, fun i _ hy => (h hy).1 i, fun x hy => (h hy).2 x rfl⟩

theorem chart_integral (hF : ContDiff ℝ ∞ F) {x : Space ι} {W : Set (Space ι)}
    (hw : Chart F x W) (a : Transition δ) (hd : 0 < δ)
    (hs : closedBall 0 δ ⊆ F '' W) :
    (∫ y in W, jac a.lift (F y) * jac F y) =
      sign F x * ∫ z : Space ι, jac a.lift z := by
  have he : (∫ z in F '' W, jac a.lift z) = ∫ z : Space ι, jac a.lift z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hn
    exact hz (hs (a.supported hd hn))
  have hdf (y : Space ι) (_ : y ∈ W) :
      HasFDerivWithinAt F (fderiv ℝ F y) W y :=
    (hF.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
  rw [← he, integral_image_eq_integral_abs_det_fderiv_smul volume
    hw.isOpen.measurableSet hdf hw.injective, ← integral_const_mul]
  apply setIntegral_congr_fun hw.isOpen.measurableSet
  intro y hy
  change jac a.lift (F y) * jac F y = sign F x * (|jac F y| * jac a.lift (F y))
  conv_lhs => rw [hw.orientation y hy]
  ac_rfl

end CQL.Orientation
