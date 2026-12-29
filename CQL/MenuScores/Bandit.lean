module

public import CQL.MenuScores.Exploration
public import CQL.Probability.FiniteConditionalIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Single-path welfare from evaluating and selecting rankings -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.MenuScores
open Probability

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [mΩ : MeasurableSpace Ω]

/-- At each date a plan is selected using the pre-menu information.
Only the response to that plan enters the next state. -/
structure Evaluation (F : Filtration ℕ mΩ) (P : Measure Ω) (R : RewardLaws I)
    (κ : Prior I) (v₀ : Valuation I) (z : ℕ → Ω → I) (r : ℕ → Ω → ℝ) : Prop where
  choice : ∀ k, Measurable[F k] (z k)
  observed : ∀ k, Measurable[F (k+1)] (r k)
  rule : ∀ x k, ExploreOrMaximize k
    (memory κ v₀ (fun j => z j x) (fun j => r j x) k) (z k x)
  draw : ∀ k, HasStepLaw P (F k) (r k) (fun x => R.law (z k x))

variable {F : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws I} {κ : Prior I} {v₀ : Valuation I}
  {z : ℕ → Ω → I} {r : ℕ → Ω → ℝ} {M₂ : ℝ} {D : ObjectiveModel I I}

theorem Evaluation.moments (h : Evaluation F P R κ v₀ z r) (hm : RewardMoments D R M₂) :
    AdaptiveMoments P F F z r (fun k x => D.mean (z k x)) M₂ := by
  have hr (k : ℕ) := (h.observed k).mono (F.le _) le_rfl
  have hs (k : ℕ) := (h.draw k).finiteConditionalIntegral (ν := R.law) (F.le k)
    (hr k) (h.choice k) (fun t => t^2) (by fun_prop) hm.squareIntegrable
  refine ⟨inferInstance,inferInstance,fun _ => le_rfl,fun k => F.mono (Nat.le_succ k),
    h.choice,fun k => (Measurable.of_discrete (f := D.mean)).comp (h.choice k),
    h.observed,fun k => (hs k).1,?_,?_⟩
  · intro k
    exact ((h.draw k).finiteConditionalIntegral (ν := R.law) (F.le k) (hr k)
      (h.choice k) id measurable_id (hm.integrable D R)).2.trans
      (.of_forall fun x => hm.mean (z k x))
  · intro k
    filter_upwards [(hs k).2] with x hx
    exact hx.trans_le (hm.secondMoment _)

theorem Evaluation.limits (h : Evaluation F P R κ v₀ z r) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      Tendsto (learningValuation κ v₀ (fun k => z k x) (fun k => r k x)) atTop (𝓝 D.mean) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (r k x - D.mean (z k x))) / n)
        atTop (𝓝 0) := by
  have ha := h.moments hm
  have hl (k : ℕ) : MemLp (r k) 2 P :=
    (memLp_two_iff_integrable_sq ((h.observed k).mono (F.le _) le_rfl).aestronglyMeasurable).mpr
      (ha.squareIntegrable k)
  filter_upwards [adaptiveVisitLaw ha κ,onlineInnovation_strongLaw F r h.observed hl
    ha.conditionalSecondMoment,ae_all_iff.mpr ha.conditionalMean] with x hx hn hc
  constructor
  · refine tendsto_pi_nhds.mpr fun i => ?_
    have ht := persistent (h.rule x) i
    have hu := ((calendar_prior_denominator (κ.val i)
      (tendsto_const_div_atTop_nhds_zero_nat (κ.val i * (v₀ i - D.mean i)))).comp ht).add
      (show Tendsto _ atTop (𝓝 (0 : ℝ)) from (hx i).2 ht)
    rw [add_zero] at hu
    apply (show Tendsto _ atTop (𝓝 (D.mean i)) by
      simpa only [zero_add] using hu.add_const (D.mean i)).congr
    intro n
    let c (k : ℕ) := z k x
    have he (k : ℕ) : visitIndicator c k i * (r k x - D.mean (z k x)) =
        visitIndicator c k i * r k x - visitIndicator c k i * D.mean i := by
      by_cases hi : z k x = i <;> simp [visitIndicator,c,hi]
    change κ.val i * (v₀ i - D.mean i) / (κ.val i + visitsBefore c n i) +
        (∑ k ∈ Finset.range n, visitIndicator c k i * (r k x - D.mean (z k x))) /
          (κ.val i + visitsBefore c n i) + D.mean i =
        learningValuation κ v₀ c (fun k => r k x) n i
    simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,← visitsBefore_eq_sum_indicator,
      learningValuation_eq_sampleAverage]
    field_simp [(prior_add_visitsBefore_pos κ c n i).ne']
    ring
  · exact hn.2.congr fun n => by
      simp only [Pi.sub_apply,show ∀ k, P[r k | F k] x = D.mean (z k x) from hc]

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
  [MeasurableSpace (ClassRanking S)] [MeasurableSingletonClass (ClassRanking S)]

/-- Direct ranking evaluation can achieve the oracle in calendar time on
a single path, including every exploratory date. -/
theorem online_oracle {R : RewardLaws (Incidence T.support)}
    {κ : Prior (ClassRanking S)} {v₀ : Valuation (ClassRanking S)}
    {z : ℕ → Ω → ClassRanking S}
    (h : Evaluation F P (planRewards T R) κ v₀ z r)
    (hm : RewardMoments (separate T) R M₂) :
    ∀ᵐ x ∂P,
      (∀ a, Tendsto (fun k => visitsBefore (fun j => z j x) k a) atTop atTop) ∧
      Tendsto (learningValuation κ v₀ (fun k => z k x) (fun k => r k x))
        atTop (𝓝 (rankingWelfare T)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, rankingWelfare T (z k x)) / n)
        atTop (𝓝 (coarseWelfare T)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, r k x) / n)
        atTop (𝓝 (coarseWelfare T)) := by
  filter_upwards [h.limits (plan_moments T R hm)] with x hx
  have ha := greedy_average T (h.rule x) hx.1
  refine ⟨persistent (h.rule x),hx.1,ha,?_⟩
  have ht := ha.add hx.2
  rw [add_zero] at ht
  apply ht.congr
  intro n
  change _ + (∑ k ∈ Finset.range n, (r k x - rankingWelfare T (z k x))) / n = _
  rw [Finset.sum_sub_distrib,sub_div]
  ring

end CQL.MenuScores
