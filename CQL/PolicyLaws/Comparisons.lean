module

public import CQL.PolicyLaws.Choices
public import CQL.Prominence.RandomPartitions
import Mathlib.Tactic.NormNum

/-!
# Comparing fixed rules as evaluation sensitivity increases

December 24, lines 6931–6935 and 8525–8530. The finite evaluations are
the long-run outcomes of the two partitions in `Uncapped.population_longrun`.
The two rules are fixed before the sensitivity tends to infinity.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.Prominence.PolicyLaw
open Uncapped

def mixedShare : Fraction := ⟨11/12, by norm_num⟩

def fineWelfare (p : Rule 3) (β : Sensitivity) : ℝ :=
  Prominence.welfare market (fineSales market p (some β)) (fineFiniteCompetitor market p β)
    (fineFiniteOutside market p β)

theorem evaluation_limits :
    Tendsto (fun β => populationProfit market (equilibriumBranch market) (11/12) (some β) sparse -
      populationProfit market (equilibriumBranch market) (11/12) (some β) initial)
        atTop (𝓝 (13/26640)) ∧
    Tendsto (fun β => fineWelfare sparse β - fineWelfare initial β) atTop (𝓝 (1/40)) ∧
    Tendsto (fun β => populationFiniteWelfare market sparse β mixedShare -
      populationFiniteWelfare market initial β mixedShare) atTop (𝓝 (1/480)) := by
  obtain ⟨_, hp, hf, hw⟩ := changed_welfare_with_greater_profit (equilibriumBranch market)
  rw [← hp, ← hf, ← hw]
  obtain ⟨ip, iw⟩ := population_evaluation market initial mixedShare
  obtain ⟨sp, sw⟩ := population_evaluation market sparse mixedShare
  exact ⟨sp.sub ip, (fine_evaluation_limits market sparse).2.2.2.2.sub
    (fine_evaluation_limits market initial).2.2.2.2, sw.sub iw⟩

/-- Strict changes and dependence on both parameters occur even if all
the evaluation sensitivities under comparison must be finite. -/
theorem finite_comparisons :
    ∀ᶠ β : Sensitivity in atTop,
      populationProfit market (equilibriumBranch market) (11/12) (some β) initial <
        populationProfit market (equilibriumBranch market) (11/12) (some β) sparse ∧
      fineWelfare initial β < fineWelfare sparse β ∧
      populationFiniteWelfare market initial β mixedShare <
        populationFiniteWelfare market sparse β mixedShare ∧
      (¬ ∃ p, Improves (1/2) (some 0) p ∧ Improves (1/2) (some β) p) ∧
      (¬ ∃ p, Improves (11/12) (some β) p ∧ Improves (1/2) (some β) p) := by
  obtain ⟨hp, hf, hw⟩ := evaluation_limits
  have hs := (FineLimits.population_limit market sparse (1/2)).sub
    (FineLimits.population_limit market initial (1/2))
  have ho := (FineLimits.population_limit market other (11/12)).sub
    (FineLimits.population_limit market initial (11/12))
  rw [(limit_differences (equilibriumBranch market) (1/2)).1] at hs
  rw [(limit_differences (equilibriumBranch market) (11/12)).2] at ho
  filter_upwards [hp.eventually_const_lt (show (0:ℝ) < 13/26640 by norm_num),
    hf.eventually_const_lt (show (0:ℝ) < 1/40 by norm_num),
    hw.eventually_const_lt (show (0:ℝ) < 1/480 by norm_num),
    hs.eventually_lt_const (show _ < (0:ℝ) by norm_num),
    ho.eventually_lt_const (show _ < (0:ℝ) by norm_num)] with β a b c d e
  refine ⟨sub_pos.mp a, sub_pos.mp b, sub_pos.mp c, ?_, ?_⟩
  · rintro ⟨p, h₀, hβ⟩
    obtain rfl := (improves_zero_iff _ _).mp h₀
    exact (sub_neg.mp d).not_ge hβ.2.2
  · rintro ⟨p, h₁, h₂⟩
    rcases sparse_endpoints h₁.1 h₁.2.1.1 h₁.2.1.2.1 with rfl | rfl
    · exact (sub_neg.mp d).not_ge h₂.2.2
    · exact (sub_neg.mp e).not_ge h₁.2.2

end CQL.Prominence.PolicyLaw
