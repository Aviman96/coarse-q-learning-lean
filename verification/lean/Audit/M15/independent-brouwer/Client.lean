module

public import Audit.M15.«independent-brouwer».Source
public import FixedPoint.Brouwer.KKM

/-! Audit-only CQL clients using only the isolated seven-module dependency. -/

@[expose] public section

noncomputable section

open CQL Set Filter
open scoped Topology

namespace CQL.Audit.M15.IndependentBrouwer

theorem compactConvexClient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactConvexFixedPoint E :=
  fun _ hne hcomp hconv _ hf hm => Brouwer.KKM.exists_fixedPoint hconv hcomp hne hm hf

theorem subtypeClient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SubtypeFixedPoint E :=
  fun _ hne hcomp hconv f hf => Brouwer.KKM.exists_fixedPoint_continuousMap hconv hcomp hne ⟨f,hf⟩

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

omit [DecidableEq S] in
theorem boxClient : ClosedBoxFixedPoint S :=
  fun l u hlu f hf hm => compactConvexClient (Valuation S) (Icc l u)
    (nonempty_Icc.mpr hlu) isCompact_Icc (convex_Icc l u) f hf hm

theorem actualFixedPoint (b : Sensitivity) : ∃ v ∈ payoffBox T, IsSVE T b v := by
  have hm : MapsTo (assessment T b) (payoffBox T) (payoffBox T) :=
    fun v _ => assessment_mem_payoffBox T b v
  have hconv : Convex ℝ (payoffBox T) := convex_Icc (payoffMin T) (payoffMax T)
  have hne : (payoffBox T).Nonempty := (nonempty_Icc.mpr (payoffMin_le_max T))
  obtain ⟨v, hv, he⟩ := Brouwer.KKM.exists_fixedPoint (s := payoffBox T) (f := assessment T b)
    hconv (isCompact_payoffBox T) hne hm (contDiff_assessment T b).continuous.continuousOn
  exact ⟨v,hv,he.symm⟩

theorem finiteClient : FiniteFibers T := by
  intro b
  obtain ⟨v, _, hv⟩ := actualFixedPoint T b
  exact ⟨⟨v,hv⟩, isCompact_sveSet T b⟩

theorem stationaryClient : JointAndNormalizedEquilibrium T := by
  intro b
  obtain ⟨v, hv, he⟩ := actualFixedPoint T b
  have hx := propensity_mem_positiveSimplex T b v
  exact ⟨v,hv,he,(isSVEPair_iff T b v _).2 ⟨rfl,he⟩,
    (normalizedDrift_eq_zero_iff T b v).2 he, ⟨mem_univ _,hx⟩,
    (jointDrift_eq_zero_iff T b v ⟨_,hx⟩).2 ⟨he,rfl⟩⟩

theorem highLimitClient : LimitingFiber T := by
  have hfin (b : Sensitivity) := (finiteClient T b).1
  exact ⟨(lsveSet_nonempty_iff T).2 (fun B => ⟨B,le_rfl,hfin B⟩),
    isCompact_lsveSet T, tendsto_sSup_infDist_lsveSet T hfin⟩

theorem ordinaryLimitExists : (veSet T).Nonempty :=
  (highLimitClient T).1.mono (lsveSet_subset_veSet T)

theorem limitingSequenceClient :
    ∃ (v : Valuation S) (b : ℕ → Sensitivity) (u : ℕ → Valuation S), StrictMono b ∧
      Tendsto b atTop atTop ∧ (∀ n, IsSVE T (b n) (u n)) ∧ Tendsto u atTop (𝓝 v) := by
  obtain ⟨v,hv⟩ := (highLimitClient T).1
  exact ⟨v,(isLSVE_iff_strictMono T v).mp hv⟩

theorem normalizedConditionalWeights (b : Sensitivity) (v : Valuation S) (s : S) :
    0 < propensity T b v s ∧
      ∑ ω ∈ menusFor T.support s, conditionalWeight T b v s ω = 1 :=
  ⟨propensity_pos T b v s, sum_conditionalWeight T b v s⟩

theorem fixedCoordinateAtEquilibrium (b : Sensitivity) (s : S)
    (h : payoffMin T s = payoffMax T s) :
    ∃ v ∈ payoffBox T, IsSVE T b v ∧ v s = payoffMin T s := by
  obtain ⟨v,hv,he⟩ := actualFixedPoint T b
  exact ⟨v,hv,he,le_antisymm ((hv.2 s).trans_eq h.symm) (hv.1 s)⟩

/-- The cycling family has a fixed first coordinate at arbitrary finite sensitivity. -/
theorem cyclingFixture (h : ℝ) (b : Sensitivity) :
    ∃ v ∈ payoffBox (Cycling.tree h), IsSVE (Cycling.tree h) b v ∧ v 0 = 0 := by
  obtain ⟨v,hv,he⟩ := actualFixedPoint (Cycling.tree h) b
  have hvect : v = Cycling.recovered h (Cycling.shares b v).1 (Cycling.shares b v).2 :=
    Eq.trans he (Cycling.assessment_eq h b v)
  exact ⟨v,hv,he,congrFun hvect 0⟩

/-- Fixing one coordinate leaves an arbitrary continuous self-map on a genuine segment. -/
theorem partiallyCollapsed (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    let l : Fin 2 → ℝ := ![-2, 4]
    let u : Fin 2 → ℝ := ![-2, 7]
    ContinuousOn f (Icc l u) → MapsTo f (Icc l u) (Icc l u) → ∃ x ∈ Icc l u, f x = x := by
  dsimp only
  exact boxClient _ _ (by intro i; fin_cases i <;> norm_num) f

omit [DecidableEq S] in
/-- The complete singleton box has a fixed point even if no coordinate varies. -/
theorem completelyCollapsed (v : Valuation S) (f : Valuation S → Valuation S)
    (hf : ContinuousOn f (Icc v v)) (hm : MapsTo f (Icc v v) (Icc v v)) :
    f v = v := by
  obtain ⟨x,hx,h⟩ := boxClient v v le_rfl f hf hm
  have hxv := le_antisymm hx.2 hx.1
  simpa [hxv] using h

/-- A map can be continuous on the singleton and fail continuity in ambient space. -/
def jump (t : ℝ) : ℝ := if t = 0 then 0 else 1

theorem restrictedContinuity_fixture :
    ContinuousOn jump ({0} : Set ℝ) ∧ ¬ ContinuousAt jump 0 ∧
    ∃ x ∈ ({0} : Set ℝ), jump x = x := by
  have hc : ContinuousOn jump ({0} : Set ℝ) := continuousOn_singleton _ _
  have hm : MapsTo jump ({0} : Set ℝ) ({0} : Set ℝ) := by
    intro x hx
    simp [Set.mem_singleton_iff.mp hx, jump]
  refine ⟨hc, ?_, compactConvexClient ℝ _ (singleton_nonempty _) isCompact_singleton
    (convex_singleton _) _ hc hm⟩
  intro hj
  have he : Tendsto jump (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [jump, ne_of_gt (show 0 < x from hx)])
  have hz : Tendsto jump (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hh : Tendsto jump (𝓝[>] 0) (𝓝 (jump 0)) := hj.continuousWithinAt
    have hzero : jump 0 = 0 := by simp [jump]
    rwa [hzero] at hh
  exact one_ne_zero (tendsto_nhds_unique he hz)

example : ∃! v : Valuation S, IsSVE T 0 v := existsUnique_isSVE_zero T
example : ClosedBoxFixedPoint (Fin 0) := boxClient

/-- Scaling displacement by its inverse norm is legitimate on the set where the
displacement is continuous and nonzero. No global nonvanishing is presumed. -/
theorem normalizedDisplacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E → E} (hf : ContinuousOn f K) (hn : ∀ x ∈ K, f x ≠ x) :
    ContinuousOn (fun x => (‖f x - x‖)⁻¹ • (f x - x)) K := by
  have hg : ContinuousOn (fun x => f x - x) K := hf.sub continuousOn_id
  exact (hg.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn x hx))).smul hg

/-- Normalizing nonnegative weights needs a positive sum only on their domain. -/
theorem normalizedWeightsOn {X ι : Type*} [TopologicalSpace X] [Fintype ι] {K : Set X}
    (a : ι → X → ℝ) (ha : ∀ i, ContinuousOn (a i) K)
    (hn : ∀ i x, x ∈ K → 0 ≤ a i x) (hp : ∀ x ∈ K, 0 < ∑ i, a i x) :
    ContinuousOn (fun x i => a i x / ∑ j, a j x) K ∧
    ∀ x ∈ K, (∀ i, 0 ≤ a i x / ∑ j, a j x) ∧ (∑ i, a i x / ∑ j, a j x) = 1 := by
  have hs : ContinuousOn (fun x => ∑ j, a j x) K :=
    continuousOn_finsetSum _ fun i _ => ha i
  refine ⟨continuousOn_pi.2 (fun i => (ha i).div hs (fun x hx => (hp x hx).ne')), ?_⟩
  intro x hx
  exact ⟨fun i => div_nonneg (hn i x hx) (hp x hx).le, by rw [← Finset.sum_div, div_self (hp x hx).ne']⟩

theorem compactness_control :
    Continuous (fun x : ℝ => x + 1) ∧ MapsTo (fun x : ℝ => x + 1) univ univ ∧
      ¬ ∃ x : ℝ, x + 1 = x := by
  refine ⟨continuous_id.add continuous_const, fun _ _ => mem_univ _, ?_⟩
  rintro ⟨x,hx⟩
  linarith

theorem convexity_control :
    let K : Set ℝ := {-1,1}
    K.Nonempty ∧ IsCompact K ∧ Continuous (fun x : ℝ => -x) ∧ MapsTo (fun x : ℝ => -x) K K ∧
      ¬ ∃ x ∈ K, -x = x := by
  dsimp only
  refine ⟨⟨1, by simp⟩, ((finite_singleton (1 : ℝ)).insert (-1)).isCompact, continuous_neg, ?_, ?_⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · norm_num
    · rw [mem_singleton_iff.mp hx]
      norm_num
  · rintro ⟨x,hx,he⟩
    rcases mem_insert_iff.mp hx with rfl | hx
    · norm_num at he
    · rw [mem_singleton_iff.mp hx] at he
      norm_num at he

#check Brouwer.KKM.exists_fixedPoint
#check Brouwer.KKM.exists_fixedPoint_continuousMap
#check actualFixedPoint
#check stationaryClient
#check highLimitClient
#check limitingSequenceClient
#print axioms Brouwer.KKM.exists_fixedPoint
#print axioms Brouwer.KKM.exists_fixedPoint_continuousMap
#print axioms compactConvexClient
#print axioms subtypeClient
#print axioms boxClient
#print axioms finiteClient
#print axioms stationaryClient
#print axioms highLimitClient
#print axioms ordinaryLimitExists
#print axioms limitingSequenceClient
#print axioms normalizedConditionalWeights
#print axioms fixedCoordinateAtEquilibrium
#print axioms cyclingFixture
#print axioms partiallyCollapsed
#print axioms completelyCollapsed
#print axioms restrictedContinuity_fixture
#print axioms normalizedDisplacement
#print axioms normalizedWeightsOn
#print axioms compactness_control
#print axioms convexity_control

end CQL.Audit.M15.IndependentBrouwer
