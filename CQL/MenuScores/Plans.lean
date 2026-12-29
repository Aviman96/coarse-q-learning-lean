module

public import CQL.MenuScores.Rankings

/-! # Exact recovery of the optimal value from consistent ranking scores -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.MenuScores
open Probability

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem direct_value (β : Sensitivity) :
    assessed T (allPlans T) (rankingWelfare T) β =
      ∑ a, logit β (rankingWelfare T) Finset.univ a * rankingWelfare T a := by
  unfold assessed allPlans
  dsimp only
  rw [← Finset.sum_mul,T.parameters.sum_mass,one_mul]

theorem direct_limit :
    Tendsto (assessed T (allPlans T) (rankingWelfare T)) atTop (𝓝 (coarseWelfare T)) := by
  obtain ⟨a,ha⟩ := (isGreatest_rankingWelfare T).1
  change Tendsto (fun β => assessed T (allPlans T) (rankingWelfare T) β) atTop (𝓝 (coarseWelfare T))
  simp only [direct_value]
  rw [← ha]
  exact maximum _ (Finset.mem_univ _) fun b _ =>
    ((isGreatest_rankingWelfare T).2 (mem_range_self b)).trans_eq ha.symm

theorem eventual_best {z : ℕ → Valuation (ClassRanking S)}
    (hz : Tendsto z atTop (𝓝 (rankingWelfare T))) :
    ∀ᶠ n in atTop, ∀ b : ClassRanking S,
      (∀ a, z n a ≤ z n b) → rankingWelfare T b = coarseWelfare T := by
  obtain ⟨a,ha⟩ := (isGreatest_rankingWelfare T).1
  rw [eventually_all]
  intro b
  by_cases hb : rankingWelfare T b = coarseWelfare T
  · exact .of_forall fun _ _ => hb
  have h : rankingWelfare T b < rankingWelfare T a := by
    rw [ha]
    exact lt_of_le_of_ne ((isGreatest_rankingWelfare T).2 (mem_range_self b)) hb
  have he := (tendsto_pi_nhds.mp hz b).eventually_lt (tendsto_pi_nhds.mp hz a) h
  exact he.mono fun n hn hi => False.elim (hn.not_ge (hi a))

variable {T} [MeasurableSpace (ClassRanking S)] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {R : RewardLaws (Incidence T.support)}
  {X : Draws Ω (ClassRanking S) (ClassRanking S)}
  {κ : Prior (ClassRanking S)} {v₀ : Valuation (ClassRanking S)}
  {β : Sensitivity} {M₂ : ℝ}

theorem ranking_evaluation (h : ObjectiveSampling (direct T) (planRewards T R) X P β κ v₀)
    (hm : RewardMoments (separate T) R M₂) :
    ∀ᵐ x ∂P,
      Tendsto (fun n => pathValue X κ v₀ n x) atTop (𝓝 (rankingWelfare T)) ∧
      (∀ᶠ n in atTop, ∀ b, (∀ a, pathValue X κ v₀ n x a ≤ pathValue X κ v₀ n x b) →
        rankingWelfare T b = coarseWelfare T) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x) / n)
        atTop (𝓝 (assessed T (allPlans T) (rankingWelfare T) β)) := by
  obtain ⟨w⟩ := T.support.nonempty_menu
  have hc : ∀ i, ∃ w, i ∈ (allPlans T w).val := fun _ => ⟨w,Finset.mem_univ _⟩
  filter_upwards [evaluates hc h (plan_moments T R hm)] with x hx
  exact ⟨hx.1,eventual_best T hx.1,hx.2⟩

end CQL.MenuScores
