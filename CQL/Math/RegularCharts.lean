module

public import CQL.Math.JacobianMaps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.DiscreteSubset

/-!
# Disjoint neighborhoods of the regular zeros

The neighborhoods are open, have constant orientation and each map
injectively onto a neighborhood of zero. The radius is chosen later to
exclude points outside all these charts.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Set Filter Metric Function
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {F : Space ι → Space ι}

def zeros (F : Space ι → Space ι) := {x | F x = 0}

def sign (F : Space ι → Space ι) (x : Space ι) : ℝ := if 0 < jac F x then 1 else -1

structure Chart (F : Space ι → Space ι) (x : Space ι) (U : Set (Space ι)) : Prop where
  mem : x ∈ U
  isOpen : IsOpen U
  injective : InjOn F U
  target : F '' U ∈ 𝓝 0
  orientation : ∀ y ∈ U, jac F y = sign F x * |jac F y|

private theorem sign_near (hF : ContDiff ℝ ∞ F) {x : Space ι} (h : jac F x ≠ 0) :
    ∀ᶠ y in 𝓝 x, jac F y = sign F x * |jac F y| := by
  rcases h.lt_or_gt with hn | hp
  · filter_upwards [(jac_continuous hF).continuousAt.eventually (Iio_mem_nhds hn)] with y hy
    rw [sign, ite_eq_right hn.not_gt, neg_one_mul, abs_of_neg (show jac F y < 0 from hy), neg_neg]
  · filter_upwards [(jac_continuous hF).continuousAt.eventually (Ioi_mem_nhds hp)] with y hy
    rw [sign, ite_eq_left hp, one_mul, abs_of_pos (show 0 < jac F y from hy)]

theorem chart_inside (hF : ContDiff ℝ ∞ F) {x : Space ι} (hx : F x = 0)
    (h : jac F x ≠ 0) {W : Set (Space ι)} (hW : W ∈ 𝓝 x) :
    ∃ U, U ⊆ W ∧ Chart F x U := by
  let L := fderiv ℝ F x
  have hi : Function.Injective L.toLinearMap := by
    refine LinearMap.ker_eq_bot.mp ?_
    by_contra hn
    exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F (e : Space ι →L[ℝ] Space ι) x :=
    hF.hasStrictFDerivAt (by simp)
  let G := hd.toOpenPartialHomeomorph F
  have hm : x ∈ G.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨U, hs, ho, hu⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hW (inter_mem (G.open_source.mem_nhds hm) (sign_near hF h)))
  refine ⟨U, fun _ hy => (hs hy).1, hu, ho, ?_, ?_, fun _ hy => (hs hy).2.2⟩
  · exact G.injOn.mono (show U ⊆ G.source from fun _ hy => (hs hy).2.1)
  · rw [← hx]
    exact G.image_mem_nhds hm (ho.mem_nhds hu)

theorem zeros_finite (hF : ContDiff ℝ ∞ F) {B : ℝ} (hB : ∀ x, ‖x - F x‖ ≤ B)
    (hr : ∀ x ∈ zeros F, jac F x ≠ 0) : (zeros F).Finite := by
  have hc : IsClosed (zeros F) := isClosed_eq hF.continuous continuous_const
  have hsub : zeros F ⊆ closedBall 0 B := by
    intro x hx
    simpa [mem_closedBall, dist_zero_right, show F x = 0 from hx] using hB x
  apply ((isCompact_closedBall _ _).of_isClosed_subset hc hsub).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, _, hu⟩ := chart_inside hF (show F x = 0 from hx) (hr x hx) univ_mem
  refine ⟨U, hu.isOpen, ?_⟩
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    exact hu.injective hy.1 hu.mem ((show F y = 0 from hy.2).trans
      (show F x = 0 from hx).symm)
  · rintro rfl
    exact ⟨hu.mem, hx⟩

theorem disjoint_charts (hF : ContDiff ℝ ∞ F) (hf : (zeros F).Finite)
    (hr : ∀ x ∈ zeros F, jac F x ≠ 0) :
    ∃ U : ↥(zeros F) → Set (Space ι), (∀ x : ↥(zeros F), Chart F x (U x)) ∧ Pairwise (Disjoint on U) := by
  obtain ⟨W, hw, hd⟩ := hf.t2_separation
  choose U hsub hu using fun x : ↥(zeros F) =>
    chart_inside hF (show F x = 0 from x.property) (hr x x.property)
      ((hw x).2.mem_nhds (hw x).1)
  exact ⟨U, hu, fun i j h => (hd i.property j.property (fun e => h (Subtype.ext e))
    ).mono (hsub i) (hsub j)⟩

end CQL.Orientation
