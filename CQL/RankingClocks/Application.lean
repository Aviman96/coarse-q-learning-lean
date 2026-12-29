module

public import CQL.RankingClocks.Hyperplanes
public import CQL.RankingClocks.Physical

/-! # The common-score and informed benchmarks with their maintained implementation -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem ranking_bound (T : ReducedTree S) :
    coarseWelfare T ≤ menuWelfare T := by
  obtain ⟨q,_,hq⟩ := (isGreatest_coarseWelfare T).1
  rw [← hq]
  exact welfare_le_menuWelfare T q

theorem decomposition (T : ReducedTree S) (B : ℝ) (hb : menuWelfare T ≤ B)
    {q : ChoiceProfile T.support} (h : q ∈ commonScoreClosure T.support) :
    welfare T q ≤ coarseWelfare T ∧ coarseWelfare T ≤ menuWelfare T ∧
      menuWelfare T ≤ B ∧ B - welfare T q =
        (B - coarseWelfare T) + (coarseWelfare T - welfare T q) := by
  refine ⟨(isGreatest_coarseWelfare T).2 ⟨q,h,rfl⟩,ranking_bound T,hb,?_⟩
  rw [sub_add_sub_cancel]

variable {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)

theorem full_decomposition {q : ChoiceProfile D.reducedTree.support}
    (h : q ∈ commonScoreClosure D.reducedTree.support) :
    welfare D.reducedTree q ≤ coarseWelfare D.reducedTree ∧
      coarseWelfare D.reducedTree ≤ menuWelfare D.reducedTree ∧
      menuWelfare D.reducedTree ≤ D.fullWelfare ∧
      D.fullWelfare - welfare D.reducedTree q =
        (D.fullWelfare - coarseWelfare D.reducedTree) +
          (coarseWelfare D.reducedTree - welfare D.reducedTree q) :=
  decomposition _ _ (fixed_means D) h

theorem menu_decomposition (μ : PhysicalMenu A → A → ℝ)
    {q : ChoiceProfile (reduced D μ).support} (h : q ∈ commonScoreClosure (reduced D μ).support) :
    welfare (reduced D μ) q ≤ coarseWelfare (reduced D μ) ∧
      coarseWelfare (reduced D μ) ≤ menuWelfare (reduced D μ) ∧
      menuWelfare (reduced D μ) ≤ full D μ ∧
      full D μ - welfare (reduced D μ) q = (full D μ - coarseWelfare (reduced D μ)) +
        (coarseWelfare (reduced D μ) - welfare (reduced D μ) q) :=
  decomposition _ _ (informed_bound D μ) h

end CQL.RankingClocks
