module

public import CQL.Core.ParameterSpace
public import CQL.Welfare.RankingOracle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

/-!
# Generic uniqueness of the common-score oracle policy

Proposition F.1, PDF pp. 96–97 (Appendix F, lines 3746–3762), and main
Proposition 3, PDF p. 28. Each tie between distinct menu selectors is
relatively closed and null in joint fixed-support parameter coordinates.
The welfare of rankings inducing the same selector may coincide everywhere.
-/

@[expose] public section

noncomputable section

namespace CQL

open Set Topology MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- The expected incidence payoff when each supported menu uses a prescribed pure selector. -/
def selectorWelfare (p : Parameters H) (a : Selector H) : ℝ :=
  ∑ ω : Menu H, p.mass ω * p.payoff ⟨ω, a ω⟩

theorem rankingWelfare_eq_selectorWelfare (T : ReducedTree S) (r : ClassRanking S) :
    rankingWelfare T r = selectorWelfare T.parameters (rankingSelector T.support r) := by
  apply Finset.sum_congr rfl
  intro ω _
  rw [payoff0_of_mem T ω.property (rankingSelector T.support r ω).property]

private theorem continuous_selectorWelfare (a : Selector H) :
    Continuous (fun p : Parameters H => selectorWelfare p a) := by
  have hc := (parametersHomeomorphProd H).continuous
  apply continuous_finsetSum
  intro ω _
  exact ((continuous_apply ω).comp (continuous_subtype_val.comp (continuous_fst.comp hc))).mul
    ((continuous_apply (⟨ω, a ω⟩ : Incidence H)).comp (continuous_snd.comp hc))

/-- On each fixed support, distinct selectors tie only in a relatively closed set. -/
theorem isClosed_selectorTie (a b : Selector H) :
    IsClosed {p : Parameters H | selectorWelfare p a = selectorWelfare p b} :=
  isClosed_eq (continuous_selectorWelfare a) (continuous_selectorWelfare b)

private def payoffForm (a : Selector H) (m : Menu H → ℝ) : (Incidence H → ℝ) →ₗ[ℝ] ℝ :=
  ∑ ω : Menu H, m ω • LinearMap.proj (⟨ω, a ω⟩ : Incidence H)

private theorem payoffForm_apply (a : Selector H) (m : Menu H → ℝ) (u : Incidence H → ℝ) :
    payoffForm a m u = ∑ ω : Menu H, m ω * u ⟨ω, a ω⟩ := by
  simp [payoffForm, LinearMap.sum_apply]

private theorem payoffForm_sub_ne_zero {a b : Selector H} {m : Menu H → ℝ}
    {ω₀ : Menu H} (hd : a ω₀ ≠ b ω₀) (hm : m ω₀ ≠ 0) : payoffForm a m - payoffForm b m ≠ 0 := by
  classical
  let i₀ : Incidence H := ⟨ω₀, a ω₀⟩
  let u (i : Incidence H) : ℝ := if i = i₀ then 1 else 0
  have ha : payoffForm a m u = m ω₀ := by
    rw [payoffForm_apply, Finset.sum_eq_single ω₀]
    · simp [u, i₀]
    · intro ω _ hne
      have hi : (⟨ω, a ω⟩ : Incidence H) ≠ i₀ := fun h => hne (congrArg Sigma.fst h)
      simp [u, hi]
    · simp
  have hb : payoffForm b m u = 0 := by
    rw [payoffForm_apply]
    apply Finset.sum_eq_zero
    intro ω _
    have hi : (⟨ω, b ω⟩ : Incidence H) ≠ i₀ := by
      intro he
      obtain rfl : ω = ω₀ := congrArg Sigma.fst he
      exact hd ((eq_of_heq (Sigma.mk.inj he).2).symm)
    simp [u, hi]
  intro he
  have h := DFunLike.congr_fun he u
  simp only [LinearMap.sub_apply, LinearMap.zero_apply, ha, hb, sub_zero] at h
  exact hm h

/-- The joint tie set has zero affine parameter measure. For each fixed mass vector, a
single differing positive-mass incidence makes the payoff equality a proper hyperplane. -/
theorem parameterNull_selectorTie {a b : Selector H} (hab : a ≠ b) :
    ParameterNull {p : Parameters H | selectorWelfare p a = selectorWelfare p b} := by
  classical
  obtain ⟨ω₀, hd⟩ : ∃ ω, a ω ≠ b ω := by simpa only [ne_eq, funext_iff, not_forall] using hab
  let m := restoreSimplexCoordinates ω₀
  let E : Set (ParameterCoordinates H) := {z | 0 < m z.1 ω₀ ∧ payoffForm a (m z.1) z.2 = payoffForm b (m z.1) z.2}
  have hm (ω : Menu H) : Continuous (fun z : ParameterCoordinates H => m z.1 ω) := by
    unfold m restoreSimplexCoordinates
    split <;> fun_prop
  have hf (d : Selector H) : Continuous (fun z : ParameterCoordinates H => payoffForm d (m z.1) z.2) := by
    simp only [payoffForm_apply]
    exact continuous_finsetSum _ fun ω _ => (hm ω).mul ((continuous_apply _).comp continuous_snd)
  have hE : MeasurableSet E :=
    (isOpen_lt continuous_const (hm ω₀)).measurableSet.inter ((isClosed_eq (hf a) (hf b)).measurableSet)
  refine ⟨ω₀, measure_mono_null (t := E) ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [E, Set.mem_ofPred_eq, selectorWelfare, parameterCoordinates_apply, m, restore_simplexCoordinates _ _ p.sum_mass,
      payoffForm_apply] using And.intro (p.mass_pos ω₀) hp
  · rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null hE
    apply Filter.Eventually.of_forall
    intro x
    by_cases h : 0 < m x ω₀
    · have hker : (payoffForm a (m x) - payoffForm b (m x)).ker ≠ ⊤ :=
        fun he => payoffForm_sub_ne_zero hd h.ne' (LinearMap.ker_eq_top.mp he)
      apply measure_mono_null (t := ↑(payoffForm a (m x) - payoffForm b (m x)).ker) _
        (Measure.addHaar_submodule volume _ hker)
      intro u hu
      exact sub_eq_zero.mpr hu.2
    · suffices Prod.mk x ⁻¹' E = ∅ by simp [this]
      exact eq_empty_iff_forall_notMem.mpr fun _ hu => h hu.1

/-- A parameter-null set has empty relative interior because the affine chart has open image. -/
theorem ParameterNull.interior_eq_empty {A : Set (Parameters H)} (hA : ParameterNull A) :
    interior A = ∅ := by
  obtain ⟨base, hz⟩ := hA
  have ho : IsOpenMap (parameterCoordinates base) :=
    ((isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp (parameterChart base).isOpenEmbedding).isOpenMap
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hne
  have hpos := (ho _ isOpen_interior).measure_pos (μ := volume) (hne.image (parameterCoordinates base))
  exact hpos.ne' (measure_mono_null (image_mono interior_subset) hz)

/-- The exact single pure policy selected at an optimum; its representing ranking may be nonunique. -/
def UniqueRankingOptimum (H : MenuSupport S) (p : Parameters H) : Prop :=
  let T : ReducedTree S := ⟨H, p⟩
  ∃ r : ClassRanking S, pureProfile (rankingSelector H r) ∈ commonScoreClosure H ∧
    welfare T (pureProfile (rankingSelector H r)) = coarseWelfare T ∧
    ∀ q ∈ commonScoreClosure H, welfare T q = coarseWelfare T → q = pureProfile (rankingSelector H r)

private theorem uniqueRankingOptimum_of_no_ties (p : Parameters H)
    (hsep : ∀ a b : Selector H, selectorWelfare p a = selectorWelfare p b → a = b) :
    UniqueRankingOptimum H p := by
  let T : ReducedTree S := ⟨H, p⟩
  obtain ⟨r, hr⟩ := (isGreatest_rankingWelfare T).1
  refine ⟨r, rankingProfile_mem_commonScoreClosure H r, (welfare_rankingProfile T r).trans hr, ?_⟩
  intro q hq hopt
  obtain ⟨μ, hμ⟩ := exists_rankingMixture_of_mem_commonScoreClosure hq
  have hle (j : ClassRanking S) := (isGreatest_rankingWelfare T).2 (mem_range_self j)
  change welfare T q = coarseWelfare T at hopt
  have hzero : ∑ j, μ j * (coarseWelfare T - rankingWelfare T j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.1.2, one_mul, ← RankingMixture.welfare_eq (T := T) hμ, hopt, sub_self]
  have hs (j : ClassRanking S) (hj : μ j ≠ 0) : rankingSelector H j = rankingSelector H r := by
    have hv := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hμ.1.1 j) (sub_nonneg.mpr (hle j))).mp
      hzero j (Finset.mem_univ _)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hj)
    exact hsep _ _ ((rankingWelfare_eq_selectorWelfare T j).symm.trans
      (he.symm.trans (hr.symm.trans (rankingWelfare_eq_selectorWelfare T r))))
  apply Subtype.ext
  rw [hμ.2]
  funext ω s
  calc
    _ = ∑ j, μ j * (pureProfile (rankingSelector H r)).val ω s := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : μ j = 0
      · simp [hj]
      · rw [hs j hj]
    _ = _ := by rw [← Finset.sum_mul, hμ.1.2, one_mul]

/-- A single relatively open, dense, full-affine-measure stratum on the entire
fixed-support joint parameter space has a unique, pure optimal policy on supported menus. -/
theorem exists_open_dense_uniqueRankingOptimum (H : MenuSupport S) :
    ∃ good : Set (Parameters H), IsOpen good ∧ Dense good ∧ ParameterNull goodᶜ ∧
      ∀ p ∈ good, UniqueRankingOptimum H p := by
  classical
  let P := {ab : Selector H × Selector H // ab.1 ≠ ab.2}
  let bad (ab : P) := {p : Parameters H | selectorWelfare p ab.val.1 = selectorWelfare p ab.val.2}
  let good := (⋃ ab, bad ab)ᶜ
  have hclosed : IsClosed (⋃ ab, bad ab) := isClosed_iUnion_of_finite fun ab => isClosed_selectorTie _ _
  let base := H.nonempty_menu.some
  have hnull : ParameterNull (⋃ ab, bad ab) := by
    apply (parameterNull_iff base _).mpr
    rw [Set.image_iUnion]
    exact measure_iUnion_null fun ab => (parameterNull_iff base _).mp (parameterNull_selectorTie ab.property)
  refine ⟨good, hclosed.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hnull.interior_eq_empty,
    (by simpa only [good, compl_compl] using hnull), ?_⟩
  intro p hp
  apply uniqueRankingOptimum_of_no_ties
  intro a b he
  by_contra hab
  exact hp (mem_iUnion.mpr ⟨⟨⟨a, b⟩, hab⟩, he⟩)

/-- Proposition F.1 and Main Proposition 3, in the manuscript’s comeager/full-measure sense. -/
theorem generically_uniqueRankingOptimum (H : MenuSupport S) : Generically (UniqueRankingOptimum H) := by
  obtain ⟨good, ho, hd, hn, hg⟩ := exists_open_dense_uniqueRankingOptimum H
  exact ⟨good, residual_of_dense_open ho hd, hn, hg⟩

end CQL
