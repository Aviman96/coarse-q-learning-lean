module

public import CQL.ExpandingVariation.Application
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Signed vector contribution from a single supported incidence

December 24, Appendix A, lines 2553–2583 and 2603–2605. The expanding
projection cannot kill every centered incidence mean. On any such
incidence the conditional mean of the innovation times its indicator
has a simple exact formula, including for nonconstant primitive rewards.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

namespace Variation

section Deterministic
variable {I : Type*} [Fintype I] [DecidableEq I]
    {T : ReducedTree I} {β : Sensitivity} {v : Valuation I}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At least one supported incidence has a nonzero transverse mean. -/
theorem witness (hv : IsSVE T β v) (he : expanding T β v)
    (e : plus (derivative T β v) ≃L[ℝ] E)
    (L : Pair I →L[ℝ] E) (hp : ∀ u, L u = e (project (derivative T β v) u)) :
    ∃ j : Incidence T.support, L (mean T j - stationary T β v) ≠ 0 := by
  by_contra! h
  have ht : differences T ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,j,rfl⟩
    change L (mean T i - mean T j) = 0
    rw [← sub_sub_sub_cancel_right (mean T i) (mean T j) (stationary T β v),
      map_sub,h,h,sub_zero]
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (nontrivial_expansion hv he)
  let u : plus (derivative T β v) := ⟨x,hx⟩
  have h0 : L u = 0 := ht (inside T β v hx)
  rw [hp,ExpandingVariation.fix] at h0
  exact hx0 (congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm)))

def cellValue (T : ReducedTree I) (β : Sensitivity)
    (L : Pair I → Pair I →L[ℝ] E) (j : Incidence T.support) (w : Pair I) :=
  ‖L w (weights T β (w.2/w.1) j • (mean T j - prediction T β (w.2/w.1)))‖^2

/-- A deterministic ball and positive constant, independent of the history and date. -/
theorem local_cell (hv : IsSVE T β v) (he : expanding T β v)
    (e : plus (derivative T β v) ≃L[ℝ] E)
    (L : Pair I → Pair I →L[ℝ] E) (hL : Continuous L)
    (hp : ∀ u, L (stationary T β v) u = e (project (derivative T β v) u)) :
    ∃ (j : Incidence T.support) (r c : ℝ), 0 < r ∧ 0 < c ∧
      ∀ w, dist w (stationary T β v) < r → c ≤ cellValue T β L j w := by
  let p := stationary T β v
  obtain ⟨j,hj⟩ := witness hv he e (L p) hp
  have hr : p.2 / p.1 = v := congrArg Prod.fst
    (sufficientToJoint_jointToSufficient (stationary_pos T β v))
  have hs : 0 < cellValue T β L j p := by
    rw [cellValue,hr,equilibrium_prediction hv,map_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (weight_pos j)]
    exact sq_pos_of_pos (mul_pos (weight_pos j) (norm_pos_iff.mpr hj))
  have hx : ContinuousAt (fun w : Pair I => w.2/w.1) p :=
    (differentiableAt_sufficientToJoint (stationary_pos T β v)).continuousAt.fst
  have hq : Continuous (fun u => weights T β u j) :=
    continuous_const.mul (contDiff_logit β j.1.val j.2.val).continuous
  have hc : ContinuousAt (cellValue T β L j) p :=
    (hL.continuousAt.clm_apply ((hq.continuousAt.comp hx).smul
      (continuousAt_const.sub ((continuous_prediction T β).continuousAt.comp hx)))).norm.pow 2
  obtain ⟨r,hR,hb⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (lt_mem_nhds (half_lt_self hs)))
  exact ⟨j,r,_,hR,half_pos hs,fun _ hw => (hb hw).le⟩

omit [Fintype I] in
theorem affine_outcome (i : I) (r : ℝ) (p : Pair I) :
    outcome i r - p = (outcome i 0 - p) + r • ((0,Pi.single i 1) : Pair I) := by
  rw [sub_add_eq_add_sub]
  congr 1
  apply Prod.ext <;> funext j <;> by_cases hj : j = i <;> simp [outcome,hj]

end Deterministic

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def cell (D : ObjectiveModel A S) (X : Draws Ω A S) (k : ℕ)
    (j : Incidence D.reducedTree.support) : Set Ω :=
  observed D X k ⁻¹' incidenceCell (D.originalMenu j.1.val) j.2.val.val

omit [IsProbabilityMeasure P] in
theorem measurable_cell (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ)
    (j : Incidence D.reducedTree.support) : MeasurableSet (cell D X k j) := by
  let := h.classDiscrete
  exact h.observedMeasurable k (measurableSet_incidenceCell _ _)

theorem conditional_cell (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (k : ℕ) (j : Incidence D.reducedTree.support) :
    let V := retainedValue D X κ v₀ k
    P[(cell D X k j).indicator (noise D X β κ v₀ k) | beforeMenu X k] =ᵐ[P]
      fun x => weights D.reducedTree β (V x) j •
        (mean D.reducedTree j - prediction D.reducedTree β (V x)) := by
  intro V
  let s := cell D X k j
  let w := D.originalMenu j.1.val
  let i := j.2.val
  let q (x : Ω) := weights D.reducedTree β (V x) j
  let y := payoff0 D.reducedTree j.1.val i
  let I := s.indicator (fun _ => (1:ℝ))
  let J := s.indicator (reward X k)
  let U := noise D X β κ v₀ k
  let d : Pair D.ActiveClass := (0,Pi.single i 1)
  let c (x : Ω) := outcome i 0 - prediction D.reducedTree β (V x)
  let := probability D R j
  have hs : MeasurableSet s := measurable_cell h k j
  have hi : Integrable I P := (integrable_const _).indicator hs
  have hr : Integrable (reward X k) P :=
    ((memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
      (h.selectedRewardMoments hm k).1).integrable one_le_two
  have hJ : Integrable J P := hr.indicator hs
  have hI : P[I | beforeMenu X k] =ᵐ[P] q := by
    refine (h.incidence_condExp k w i.val (g := fun _ => (1:ℝ)) measurable_const
      (integrable_const 1)).trans (.of_forall fun x => ?_)
    change rawMenuMass D (D.originalMenu j.1.val) * logit β _ _ j.2.val.val *
      (∫ _ : ℝ, (1:ℝ) ∂law D R j) = _
    rw [mass,original_logit _ _ j.2.property,integral_const,probReal_univ,one_smul,mul_one]
    rfl
  have hY : P[J | beforeMenu X k] =ᵐ[P] fun x => q x * y := by
    refine (h.incidence_condExp k w i.val (g := id) measurable_id hr).trans
      (.of_forall fun x => ?_)
    change rawMenuMass D (D.originalMenu j.1.val) * logit β _ _ j.2.val.val *
      (∫ r : ℝ, r ∂law D R j) = _
    rw [mass,original_logit _ _ j.2.property]
    have hy : (∫ r : ℝ, r ∂law D R j) = y := by
      unfold y i
      rw [payoff0_of_mem D.reducedTree j.1.property j.2.property]
      exact mixture_incidence_mean D R hm j
    rw [hy]
    rfl
  have hc : Measurable[beforeMenu X k] c :=
    measurable_const.sub ((continuous_prediction D.reducedTree β).measurable.comp
      (h.jointState_measurable k).fst)
  have he : s.indicator U = I • c + fun x => J x • d := by
    funext x
    by_cases hx : x ∈ s
    · have hchoice : X.choice k x = i.val := hx.2.1
      simp only [I,J,Pi.add_apply,Pi.smul_apply',indicator_of_mem hx,one_smul]
      unfold U
      rw [choice_eq i k hchoice,affine_outcome]
    · simp [hx,I,J]
  have hid : Integrable (fun x => J x • d) P := hJ.smul_const d
  have hic : Integrable (I • c) P := by
    rw [eq_sub_iff_add_eq.mpr he.symm]
    exact (((noise_moment h hm k).integrable one_le_two).indicator hs).sub hid
  change P[s.indicator U | beforeMenu X k] =ᵐ[P] _
  rw [he]
  refine (condExp_add hic hid _).trans ?_
  have h₁ := condExp_smul_of_aestronglyMeasurable_right hi hic hc.aestronglyMeasurable
  have h₂ := ((ContinuousLinearMap.toSpanSingleton ℝ d).comp_condExp_comm
    (m := beforeMenu X k) hJ).symm
  filter_upwards [h₁,h₂,hI,hY] with x hx hd hi' hy'
  change P[fun z => J z • d | beforeMenu X k] x = P[J | beforeMenu X k] x • d at hd
  rw [Pi.add_apply,hx,hd,Pi.smul_apply',hi',hy',mul_smul,← smul_add]
  exact congrArg (q x • ·) (affine_outcome i y (prediction D.reducedTree β (V x))).symm

end Variation
end CQL.TransverseEscape
