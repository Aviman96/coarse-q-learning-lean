module

public import CQL.RankingClocks.Lottery
public import CQL.Welfare.OracleEquality
public import CQL.Welfare.GenericRanking

/-! # The finite-score supremum and its attainment criterion -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem normalize (H : MenuSupport S) (β : Sensitivity) (v : Valuation S) :
    logitProfile H β v = logitProfile H 1 ((β:ℝ) • v) := by
  apply Subtype.ext
  funext m i
  simp [logitProfile,logit,logitDenom]

theorem attainable (H : MenuSupport S) {β : Sensitivity} (hb : 0 < β) :
    range (logitProfile H β) = range (logitProfile H 1) := by
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(normalize H β v).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(β:ℝ)⁻¹ • v,?_⟩
    rw [normalize H β,smul_inv_smul₀ (show (β:ℝ) ≠ 0 from (show 0 < (β:ℝ) from hb).ne')]

theorem finite_supremum (T : ReducedTree S) {β : Sensitivity} (hb : 0 < β) :
    IsLUB (welfare T '' range (logitProfile T.support β)) (coarseWelfare T) := by
  rw [attainable T.support hb]
  obtain ⟨⟨q,hq,hw⟩,hm⟩ := isGreatest_coarseWelfare T
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact hm ⟨x,subset_closure hx,rfl⟩
  · intro a ha
    rw [← hw]
    apply closure_minimal _ (isClosed_le (continuous_welfare T) continuous_const) hq
    exact fun x hx => ha ⟨x,hx,rfl⟩

theorem finite_iff (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    welfare T (logitProfile T.support β v) = coarseWelfare T ↔
    ∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r' :=
  expectedWelfare_eq_coarse_iff T β (v,0)

theorem limit_needed (T : ReducedTree S) {β : Sensitivity} (hb : 0 < β)
    {r r' : ClassRanking S} (hne : rankingWelfare T r ≠ rankingWelfare T r') :
    IsLUB (welfare T '' range (logitProfile T.support β)) (coarseWelfare T) ∧
    ∀ v, welfare T (logitProfile T.support β v) < coarseWelfare T :=
  ⟨finite_supremum T hb,fun v => (expectedWelfare_lt_coarse_iff T β (v,0)).mpr
    (fun h => hne (h r r'))⟩

end CQL.RankingClocks
