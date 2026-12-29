module

public import CQL.Core.Assessment
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
# Welfare and the informed common-score value

Appendix F, lines 3674–3708 (PDF p. 96). The closure is taken in the feasible
profile subtype, with its finite-product subspace topology.
-/

@[expose] public section

noncomputable section

namespace CQL

open Set

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Expected reward with the menu law and the within-class implementation held fixed. -/
def welfare (T : ReducedTree S) (q : ChoiceProfile T.support) : ℝ :=
  ∑ ω, T.parameters.mass ω * ∑ s ∈ ω.val, q.val ω s * payoff0 T ω.val s

theorem welfare_eq_sum_profileRewardMass (T : ReducedTree S) (q : ChoiceProfile T.support) :
    welfare T q = ∑ s, profileRewardMass T q s := by
  simp_rw [profileRewardMass_eq_sum_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by simp [q.of_notMem ω hs]

theorem continuous_welfare (T : ReducedTree S) : Continuous (welfare T) := by
  apply continuous_finsetSum
  intro ω _
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro s _
  have hω : Continuous (fun q : ChoiceProfile T.support => q.val ω) :=
    (continuous_apply ω (A := fun _ => S → ℝ)).comp continuous_subtype_val
  exact ((continuous_apply s (A := fun _ => ℝ)).comp hω).mul_const _

/-- All feasible profiles form a compact product of row simplexes, including singleton rows. -/
theorem isCompact_feasible (H : MenuSupport S) : IsCompact {q : RawProfile H | Feasible q} := by
  apply (isCompact_Icc (a := (0 : RawProfile H)) (b := 1)).of_isClosed_subset
  · simp only [Feasible, ofPred_forall, ofPred_and]
    apply isClosed_iInter
    intro ω
    refine (isClosed_iInter fun s => isClosed_le continuous_const (by fun_prop)).inter ?_
    refine (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · intro q hq
    exact ⟨fun ω s => (hq ω).1 s, fun ω s => ChoiceProfile.le_one ⟨q, hq⟩ ω s⟩

/-- Closure of all common, unrestricted real score indices at unit sensitivity. -/
def commonScoreClosure (H : MenuSupport S) : Set (ChoiceProfile H) :=
  closure (range (logitProfile H 1))

theorem commonScoreClosure_nonempty (H : MenuSupport S) : (commonScoreClosure H).Nonempty :=
  ⟨logitProfile H 1 0, subset_closure (mem_range_self _)⟩

theorem isCompact_commonScoreClosure (H : MenuSupport S) : IsCompact (commonScoreClosure H) := by
  let _ : CompactSpace (ChoiceProfile H) := isCompact_iff_compactSpace.mp (isCompact_feasible H)
  exact isClosed_closure.isCompact

/-- The maximum in (F.1), defined over the logit closure and attained by compactness. -/
def coarseWelfare (T : ReducedTree S) : ℝ :=
  sSup (welfare T '' commonScoreClosure T.support)

theorem isGreatest_coarseWelfare (T : ReducedTree S) :
    IsGreatest (welfare T '' commonScoreClosure T.support) (coarseWelfare T) := by
  obtain ⟨q, hq, hmax⟩ := (isCompact_commonScoreClosure T.support).exists_isMaxOn
    (commonScoreClosure_nonempty _) (continuous_welfare T).continuousOn
  have h : IsGreatest (welfare T '' commonScoreClosure T.support) (welfare T q) := by
    refine ⟨mem_image_of_mem _ hq, ?_⟩
    rintro z ⟨r, hr, rfl⟩
    exact hmax hr
  rwa [coarseWelfare, h.csSup_eq]

end CQL
