module

public import CQL.Math.RegularIndex
import Mathlib.Tactic.Linarith

/-!
# An oriented count with one component pointing down at infinity

A smooth map having a strictly negative component outside a ball has
oriented count zero at the origin whenever all its zeros are regular.
Only the values outside that ball impose a condition at infinity.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {F : Space ι → Space ι}
    {B : ℝ} {i : ι} {U : ↥(zeros F) → Set (Space ι)}

private theorem neg_finite (hF : ContDiff ℝ ∞ F) (hB : ∀ x, B < ‖x‖ → F x i < 0)
    (hr : ∀ x ∈ zeros F, jac F x ≠ 0) : (zeros F).Finite := by
  have hc : IsClosed (zeros F) := isClosed_eq hF.continuous continuous_const
  have hsub : zeros F ⊆ closedBall 0 B := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    exact (hB x h).ne (congrFun (show F x = 0 from hx) i)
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

private def cut (B : ℝ) (F : Space ι → Space ι) (x : Space ι) : Space ι :=
  cutoff (B+1) x • F x - (1 - cutoff (B+1) x) • (fun _ => 1)

private theorem cut_smooth (hF : ContDiff ℝ ∞ F) (B : ℝ) : ContDiff ℝ ∞ (cut B F) :=
  ((cutoff_smooth _).smul hF).sub ((contDiff_const.sub (cutoff_smooth _)).smul contDiff_const)

private theorem cut_agree (hB : ∀ x, B < ‖x‖ → F x i < 0) (hb : 0 ≤ B)
    {x : Space ι} (hx : F x = 0 ∨ cut B F x = 0) :
    cut B F =ᶠ[𝓝 x] F := by
  have h : ‖x‖ < B+1 := by
    by_contra! hu
    have hh := hB x (by linarith)
    rcases hx with he | he
    · exact hh.ne (congrFun he i)
    have h' := congrFun he i
    simp only [cut, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h'
    obtain ⟨hl,hr⟩ := cutoff_mem (B+1) x
    rcases hl.eq_or_lt with hz | hp
    · rw [← hz] at h'
      norm_num at h'
    · linarith [mul_neg_of_pos_of_neg hp hh]
  filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds h)] with y hy
  rw [cut, cutoff_one (by linarith : 0 ≤ B+1) (le_of_lt hy), one_smul,
    sub_self, zero_smul, sub_zero]

private theorem far_cut (hb : 0 ≤ B) (x : Space ι) (h : B + 1 + 1 < ‖x‖) :
    cut B F x = fun _ => -1 := by
  rw [cut, cutoff_zero (by linarith : 0 ≤ B+1) h, zero_smul, sub_zero, one_smul, zero_sub]
  rfl

private theorem balance_const [Nonempty ι] [Fintype ↥(zeros F)] (hF : ContDiff ℝ ∞ F)
    (hB : ∀ x, B < ‖x‖ → F x = fun _ => -1) (hr : ∀ x ∈ zeros F, jac F x ≠ 0) :
    ∑ i : ↥(zeros F), sign F i = 0 := by
  classical
  let i := Classical.arbitrary ι
  have hn (x : Space ι) (h : B < ‖x‖) : F x i < 0 := by rw [hB x h]; norm_num
  obtain ⟨U, hU, hsep⟩ := disjoint_charts hF (neg_finite hF hn hr) hr
  have he : ∀ᶠ y in 𝓝 (0 : Space ι), ∀ j, y ∈ F '' U j :=
    eventually_all.mpr fun j => (hU j).target
  let K := closedBall (0 : Space ι) B \ ⋃ j, U j
  have hc : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_iUnion fun j => (hU j).isOpen)
  have hz : (0 : Space ι) ∉ F '' K := by
    rintro ⟨x,hx,h⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨x,h⟩,(hU ⟨x,h⟩).mem⟩)
  have hy : ∀ᶠ y in 𝓝 (0 : Space ι), ∀ x, F x = y → x ∈ ⋃ j, U j := by
    filter_upwards [(hc.image hF.continuous).isClosed.isOpen_compl.mem_nhds hz,
      (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds
        (show (-1:ℝ) < (0 : Space ι) i by norm_num))] with y hy hb x hx
    by_contra h
    apply hy
    refine ⟨x,⟨?_,h⟩,hx⟩
    rw [mem_closedBall, dist_zero_right]
    by_contra! h'
    exact (show (-1:ℝ) < y i from hb).ne (congrFun ((hB x h').symm.trans hx) i)
  obtain ⟨r, hr0, h⟩ := nhds_basis_closedBall.mem_iff.mp (he.and hy)
  have hs (j : ↥(zeros F)) : closedBall 0 r ⊆ F '' U j := fun _ hy => (h hy).1 j
  have hcov (x : Space ι) (hx : F x ∈ closedBall 0 r) : x ∈ ⋃ j, U j := (h hx).2 x rfl
  obtain ⟨a⟩ := transition_exists hr0
  let g := fun x => jac a.lift (F x) * jac F x
  have hg : ∀ x ∉ ⋃ j, U j, g x = 0 := by
    intro x hx
    exact mul_eq_zero_of_left (by
      by_contra hn
      exact hx (hcov x (a.supported hr0 hn))) _
  let G := fun _ : Space ι => a.lift (fun _ : ι => -1)
  have hj : jac G = 0 := by
    funext x
    have hz : fderiv ℝ G x = 0 := (hasFDerivAt_const _ _).fderiv
    rw [jac, hz, Pi.zero_apply]
    change LinearMap.det (0 : Space ι →ₗ[ℝ] Space ι) = 0
    rw [LinearMap.det_zero, zero_pow (Module.finrank_pos.ne' : Module.finrank ℝ (Space ι) ≠ 0)]
  have support (j : ι) : HasCompactSupport (rows (a.lift ∘ F) j - rows G j) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space ι) B)
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h'
    apply hx
    simp only [Pi.sub_apply, rows, Function.comp_apply, G, hB x h', sub_self]
  obtain ⟨hi, heq⟩ := integral_jac_eq (a.smooth_lift.comp hF) contDiff_const support
    (by rw [hj]; simp)
  have eq : jac (a.lift ∘ F) = g := funext (jac_comp hF a.smooth_lift)
  rw [eq] at hi heq
  rw [hj] at heq
  change (∫ x, g x) = ∫ _ : Space ι, (0 : ℝ) at heq
  rw [integral_zero] at heq
  have hm (j : ↥(zeros F)) := (hU j).isOpen.measurableSet
  apply mul_right_cancel₀ (a.integral_pos (ι := ι) hr0).ne'
  rw [zero_mul, Finset.sum_mul]
  calc
    _ = ∑ j, ∫ x in U j, g x :=
        Finset.sum_congr rfl fun j _ => (chart_integral hF (hU j) a hr0 (hs j)).symm
    _ = ∫ x in ⋃ j, U j, g x :=
        (integral_iUnion_fintype hm hsep (fun _ => hi.integrableOn)).symm
    _ = ∫ x, g x := setIntegral_eq_integral_of_forall_compl_eq_zero hg
    _ = _ := heq

theorem balance (hF : ContDiff ℝ ∞ F) (hb : 0 ≤ B)
    (hB : ∀ x, B < ‖x‖ → F x i < 0) (hr : ∀ x ∈ zeros F, jac F x ≠ 0) :
    (zeros F).Finite ∧ ∀ [Fintype ↥(zeros F)], ∑ j : ↥(zeros F), sign F j = 0 := by
  classical
  let _ : Nonempty ι := ⟨i⟩
  have eq (x : Space ι) : x ∈ zeros F ↔ x ∈ zeros (cut B F) := by
    constructor
    · intro h
      exact (cut_agree hB hb (Or.inl h)).self_of_nhds.trans h
    · intro h
      exact (cut_agree hB hb (Or.inr h)).self_of_nhds.symm.trans h
  have hj (x : Space ι) (h : x ∈ zeros F) : jac (cut B F) x = jac F x :=
    congrArg ContinuousLinearMap.det ((cut_agree hB hb (Or.inl h)).fderiv_eq (𝕜 := ℝ))
  have hr' (x : Space ι) (h : x ∈ zeros (cut B F)) : jac (cut B F) x ≠ 0 := by
    rw [hj x ((eq x).mpr h)]
    exact hr _ ((eq x).mpr h)
  refine ⟨neg_finite hF hB hr, ?_⟩
  intro inst
  let e : ↥(zeros F) ≃ ↥(zeros (cut B F)) := ⟨fun x => ⟨x.val,(eq x.val).mp x.property⟩,
    fun x => ⟨x.val, (eq x.val).mpr x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let _ := Fintype.ofEquiv _ e
  refine Eq.trans ?_ (balance_const (cut_smooth hF B) (far_cut hb) hr')
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  change sign F j = sign (cut B F) j
  rw [sign, sign, hj _ j.property]

end CQL.Projection
