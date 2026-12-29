module

public import CQL.Wine.Low
public import CQL.Wine.High
public import CQL.Welfare.RankingOracle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The oracle and losses after convergence

December 24, lines 1243–1251 and 6623–6646, Appendix F.6 (F.13).
The calculation is for every feasible policy. Only the high-sensitivity
limits specialize to the two stated equilibrium branches.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

theorem welfare_eq (z : ℝ) (p : ChoiceProfile support) :
    welfare (tree z) p = (1 + p.val pair 0 + 2*z) / 3 := by
  rw [welfare_eq_sum_profileRewardMass (tree z) p, (profile_masses z p).2, Fin.sum_univ_two]
  dsimp
  ring

theorem coarse_eq (z : ℝ) : coarseWelfare (tree z) = (2 + 2*z) / 3 := by
  have hg := isGreatest_coarseWelfare (tree z)
  apply le_antisymm
  · obtain ⟨p, _, hp⟩ := hg.1
    rw [← hp, welfare_eq z p]
    linarith [p.le_one pair 0]
  · have hm : pureProfile (H := support) (prefer 0) ∈ commonScoreClosure support :=
      prefer_B.pureProfile_mem_commonScoreClosure
    have hw := hg.2 (mem_image_of_mem _ hm)
    rw [welfare_eq, pureProfile_apply, prefer_pair, ite_eq_left rfl] at hw
    linarith

theorem loss_eq (z : ℝ) (p : ChoiceProfile support) :
    coarseWelfare (tree z) - welfare (tree z) p = (1 - p.val pair 0) / 3 := by
  rw [coarse_eq, welfare_eq]
  ring

/-- All rankings and all randomized policies have the same shift. -/
theorem singleton_shift (z w : ℝ) (p : ChoiceProfile support) :
    welfare (tree z) p - welfare (tree w) p = 2*(z-w)/3 ∧
    coarseWelfare (tree z) - welfare (tree z) p =
      coarseWelfare (tree w) - welfare (tree w) p := by
  rw [loss_eq, loss_eq, welfare_eq, welfare_eq]
  exact ⟨by ring, rfl⟩

theorem ranking_law (z : ℝ) (r : ClassRanking Label) :
    rankingWelfare (tree z) r =
      (1 + (if (rankingSelector support r pair).val = 0 then 1 else 0) + 2*z) / 3 := by
  rw [← welfare_rankingProfile]
  exact (welfare_eq z (pureProfile (H := support) (rankingSelector support r))).trans
    (by simp [eq_comm])

theorem maximizing_iff (z : ℝ) (r : ClassRanking Label) :
    rankingWelfare (tree z) r = coarseWelfare (tree z) ↔ (rankingSelector support r pair).val = 0 := by
  rw [ranking_law, coarse_eq]
  split <;> constructor <;> intro h <;> first | assumption | contradiction | linarith

theorem oracle (z : ℝ) :
    (∃ r, rankingWelfare (tree z) r = coarseWelfare (tree z)) ∧
    ∀ r, IsMaximizingRanking (tree z) r ↔ (rankingSelector support r pair).val = 0 := by
  have hu := isGreatest_rankingWelfare (tree z)
  obtain ⟨r, hr⟩ := hu.1
  refine ⟨⟨r,hr⟩, fun s => ?_⟩
  rw [← maximizing_iff, IsMaximizingRanking]
  simp only [welfare_rankingProfile]
  constructor
  · intro hm
    exact (hu.2 (mem_range_self s)).antisymm (hr ▸ hm r)
  · intro he t
    exact (hu.2 (mem_range_self t)).trans_eq he.symm

def equilibriumLoss (z : ℝ) (β : Sensitivity) (v : Valuation Label) :=
  coarseWelfare (tree z) - welfare (tree z) (logitProfile support β v)

theorem equilibriumLoss_eq (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    equilibriumLoss z β v = (1 - logit β v {0, 1} 0) / 3 :=
  loss_eq z (logitProfile support β v)

theorem loss_limits :
    Tendsto (fun β => equilibriumLoss 0 β (chianti β)) atTop (𝓝 (1/3)) ∧
    Tendsto (fun β => equilibriumLoss (11/3) β (high β)) atTop (𝓝 (1/9)) := by
  have hc := (low_choice_limits.1.const_sub 1).div_const 3
  have hh := (high_limits.2.1.const_sub 1).div_const 3
  rw [sub_zero] at hc
  rw [show (1 - 2/3:ℝ) / 3 = 1/9 by norm_num] at hh
  exact ⟨hc.congr fun _ => (equilibriumLoss_eq _ _ _).symm,
    hh.congr fun _ => (equilibriumLoss_eq _ _ _).symm⟩

end CQL.Wine
