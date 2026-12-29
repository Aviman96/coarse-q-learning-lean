module

public import CQL.Core.Equilibrium
public import CQL.Core.ParameterSpace
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite-sensitivity equilibria

Appendix B.1(i), lines 735–747 and 769–782, PDF p. 56. Sensitivities
have the relative topology of the nonnegative half-line. The common compact
payoff box may have constant coordinates.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem assessment_zero_eq (v : Valuation S) : assessment T 0 v = assessment T 0 0 := by
  funext s
  rw [assessment_zero, assessment_zero]

theorem isSVE_zero_iff (v : Valuation S) : IsSVE T 0 v ↔ v = assessment T 0 0 := by
  unfold IsSVE
  rw [assessment_zero_eq T v]

theorem sveSet_zero : sveSet T 0 = {assessment T 0 0} :=
  Set.ext (isSVE_zero_iff T)

theorem existsUnique_isSVE_zero : ∃! v : Valuation S, IsSVE T 0 v :=
  ⟨assessment T 0 0, (isSVE_zero_iff T _).2 rfl, fun v => (isSVE_zero_iff T v).1⟩

/-- At the zero fiber the valuation derivative of the residual is the identity. -/
theorem hasFDerivAt_zero_residual (v : Valuation S) :
    HasFDerivAt (fun u : Valuation S => u - assessment T 0 u)
      (ContinuousLinearMap.id ℝ (Valuation S)) v := by
  simp_rw [assessment_zero_eq T]
  exact (hasFDerivAt_id v).sub_const _

theorem sveSet_subset_intrinsicInterior (b : Sensitivity) :
    sveSet T b ⊆ intrinsicInterior ℝ (payoffBox T) := fun _ h => IsSVE.mem_intrinsicInterior h

theorem sveSet_subset_payoffBox (b : Sensitivity) : sveSet T b ⊆ payoffBox T :=
  fun v hv => ((mem_sveSet_iff T b v).1 hv).1

theorem isCompact_payoffBox : IsCompact (payoffBox T) := isCompact_Icc

theorem continuous_choiceProfile_entry {H : MenuSupport S} (ω : Menu H) (s : S) :
    Continuous (fun q : ChoiceProfile H => q.val ω s) :=
  (continuous_apply s).comp ((continuous_apply ω).comp continuous_subtype_val)

/-- Selection and reward masses are continuous on all feasible profiles, including faces. -/
theorem continuous_selectionMass_profile (s : S) :
    Continuous (fun q : ChoiceProfile T.support => selectionMass T q s) := by
  exact continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_choiceProfile_entry ω s)

theorem continuous_profileRewardMass_profile (s : S) :
    Continuous (fun q : ChoiceProfile T.support => profileRewardMass T q s) := by
  exact continuous_finsetSum _ fun ω _ =>
    ((continuous_choiceProfile_entry ω s).const_mul (T.parameters.mass ω)).mul_const (payoff0 T ω.val s)

/-- Joint variation in scores and nonnegative sensitivity, including the zero endpoint. -/
theorem continuous_logitProfile_joint (H : MenuSupport S) :
    Continuous (fun z : Valuation S × Sensitivity => logitProfile H z.2 z.1) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ω
  apply continuous_pi
  intro s
  by_cases hs : s ∈ ω.val
  · simp only [logit_of_mem _ _ hs, logitDenom]
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun z => (denom_pos z.2 z.1 ⟨s, hs⟩).ne'
  · simp only [logit_of_notMem _ _ hs]
    exact continuous_const

theorem continuous_assessment_joint :
    Continuous (fun z : Valuation S × Sensitivity => assessment T z.2 z.1) := by
  apply continuous_pi
  intro s
  exact ((continuous_profileRewardMass_profile T s).comp (continuous_logitProfile_joint T.support)).div
    ((continuous_selectionMass_profile T s).comp (continuous_logitProfile_joint T.support))
    (fun z => (propensity_pos T z.2 z.1 s).ne')

/-- The extension to real sensitivities uses the unit-sensitivity assessment on scaled scores. -/
theorem exists_analyticOnNhd_assessment_extension :
    ∃ G : Valuation S × ℝ → Valuation S, AnalyticOnNhd ℝ G univ ∧
      ∀ (v : Valuation S) (b : Sensitivity), G (v, (b : ℝ)) = assessment T b v := by
  let scores (z : Valuation S × ℝ) (s : S) := z.2 * z.1 s
  refine ⟨fun z => assessment T 1 (scores z), ?_, ?_⟩
  · intro z _
    have he (r : S) : AnalyticAt ℝ (fun y : Valuation S × ℝ => Real.exp (scores y r)) z := by
      have hcoord : AnalyticAt ℝ (fun y : Valuation S × ℝ => y.1 r) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) r).analyticAt z.1).comp
          (analyticAt_fst (𝕜 := ℝ) (p := z))
      exact ((analyticAt_snd (𝕜 := ℝ) (p := z)).fun_mul hcoord).rexp'
    have hlogit (ω : Menu T.support) (s : S) (hs : s ∈ ω.val) :
        AnalyticAt ℝ (fun y => logit 1 (scores y) ω.val s) z := by
      simp only [logit_of_mem _ _ hs, logitDenom, NNReal.coe_one, one_mul]
      apply (he s).fun_div (Finset.analyticAt_fun_sum _ (fun r _ => he r))
      exact (Finset.sum_pos (fun r _ => Real.exp_pos (scores z r)) (T.support.menu_ne _ ω.property)).ne'
    apply AnalyticAt.pi (f := fun s y => assessment T 1 (scores y) s)
    intro s
    unfold assessment rewardMass profileRewardMass propensity selectionMass logitProfile
    apply AnalyticAt.fun_div
    · apply Finset.analyticAt_fun_sum
      intro ω hω
      exact ((analyticAt_const.fun_mul (hlogit ω s (mem_menusFor.mp hω))).fun_mul analyticAt_const)
    · apply Finset.analyticAt_fun_sum
      intro ω hω
      exact analyticAt_const.fun_mul (hlogit ω s (mem_menusFor.mp hω))
    · exact (propensity_pos T 1 (scores z) s).ne'
  · intro v b
    have hprof : logitProfile T.support 1 (scores (v, (b : ℝ))) = logitProfile T.support b v := by
      apply Subtype.ext
      funext ω s
      simp [logitProfile, logit, logitDenom, scores]
    exact congrArg (fun q : ChoiceProfile T.support => fun s =>
      profileRewardMass T q s / selectionMass T q s) hprof

theorem isClosed_sveGraph : IsClosed {z : Valuation S × Sensitivity | IsSVE T z.2 z.1} :=
  isClosed_eq continuous_fst (continuous_assessment_joint T)

theorem isClosed_sveSet (b : Sensitivity) : IsClosed (sveSet T b) :=
  (isClosed_sveGraph T).preimage (continuous_id.prodMk (continuous_const (y := b)))

theorem isCompact_sveSet (b : Sensitivity) : IsCompact (sveSet T b) :=
  (isCompact_payoffBox T).of_isClosed_subset (isClosed_sveSet T b) (sveSet_subset_payoffBox T b)

/-- A compact range of sensitivities has a compact slice of the graph. -/
theorem isCompact_sveGraph_slice {J : Set Sensitivity} (hJ : IsCompact J) :
    IsCompact {z : Valuation S × Sensitivity | z.2 ∈ J ∧ IsSVE T z.2 z.1} :=
  ((isCompact_payoffBox T).prod hJ).of_isClosed_subset
    ((hJ.isClosed.preimage continuous_snd).inter (isClosed_sveGraph T))
    (fun z hz => ⟨sveSet_subset_payoffBox T z.2 hz.2, hz.1⟩)

theorem isSVE_of_tendsto {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    {b₀ : Sensitivity} {v : Valuation S} (hb : Tendsto b atTop (𝓝 b₀))
    (hu : Tendsto u atTop (𝓝 v)) (h : ∀ n, IsSVE T (b n) (u n)) : IsSVE T b₀ v :=
  (isClosed_sveGraph T).mem_of_tendsto (hu.prodMk_nhds hb) (.of_forall h)

theorem upperHemicontinuous_sveSet : UpperHemicontinuous (sveSet T) := by
  intro b
  apply UpperHemicontinuousAt.of_sequences (isCompact_payoffBox T).isSeqCompact
    (.of_forall (sveSet_subset_payoffBox T))
  exact fun _ hb _ h _ hu => isSVE_of_tendsto T hb hu h

end CQL
