module

public import CQL.MenuScores.Kernel
import CQL.Equilibrium.Derivatives

/-!
# Learning from the observation kernel alone

No assumption on counterfactual reward vectors is needed for an observer
whose conditional law is the stated law of menu, choice and response.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.MenuScores
open Probability Cycling.Robust.Attainment.Sampling

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {T : ReducedTree S} {B : Menu T.support → PhysicalMenu I} {f : Valuation I}
  [MeasurableSpace I] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {R : RewardLaws I} {Y : ℕ → Ω → Observation I}
  {κ : Prior I} {v₀ : Valuation I} {β : Sensitivity} {M₂ : ℝ}

/-- The information used by a score learner consists of past availability,
chosen indices and observed responses. -/
structure ScoreSampling (T : ReducedTree S) (B : Menu T.support → PhysicalMenu I)
    (R : RewardLaws I) (Y : ℕ → Ω → Observation I) (P : Measure Ω)
    (β : Sensitivity) (κ : Prior I) (v₀ : Valuation I) : Prop where
  measurable : ∀ k, Measurable (Y k)
  step : ∀ k, HasStepLaw P (historyInfo Y k) (Y k)
    (fun x => scoreStep T B R β (valueAtHistory κ v₀ (past Y k x)))

theorem score_sampling {X : Draws Ω I I}
    (h : ObjectiveSampling (experiment T B f) R X P β κ v₀) :
    ScoreSampling T B R (observed (experiment T B f) X) P β κ v₀ := by
  refine ⟨h.observedMeasurable, fun k => ?_⟩
  simpa only [reduced_eq_scoreStep] using h.observedStepLaw k

variable [IsProbabilityMeasure P] [MeasurableSingletonClass I]

theorem ScoreSampling.history {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : Draws Ω' I I}
    (h : ScoreSampling T B R Y P β κ v₀)
    (hx : ObjectiveSampling (experiment T B f) R X P' β κ v₀) :
    P.map (fun x k => Y k x) =
      P'.map (fun x k => observed (experiment T B f) X k x) := by
  have he (k : ℕ) : HasStepLaw P (historyInfo Y k) (Y k)
      (fun x => reducedStep (experiment T B f) R β (valueAtHistory κ v₀ (past Y k x))) := by
    simpa only [reduced_eq_scoreStep] using h.step k
  exact (history_law_unique P P' _ _ h.measurable hx.observedMeasurable
    (fun _ z => reducedStep (experiment T B f) R β (valueAtHistory κ v₀ z))
    (fun k => (measurable_reducedStep _ _ _).comp (measurable_valueAtHistory _ _ k))
    he hx.observedStepLaw).2

theorem ScoreSampling.transfer (h : ScoreSampling T B R Y P β κ v₀) (f : Valuation I)
    {E : (ℕ → Observation I) → Prop} (he : MeasurableSet {z | E z})
    (hx : ∀ X : Draws (Space I) I I,
      ObjectiveSampling (experiment T B f) R X (law I) β κ v₀ →
      ∀ᵐ x ∂law I, E (fun k => observed (experiment T B f) X k x)) :
    ∀ᵐ x ∂P, E (fun k => Y k x) := by
  obtain ⟨X,hs⟩ := realizes T B f R β κ v₀
  rw [← ae_map_iff (measurable_pi_iff.mpr h.measurable).aemeasurable he,
    h.history hs,ae_map_iff (measurable_pi_iff.mpr hs.observedMeasurable).aemeasurable he]
  exact hx X hs

/-- Pre-menu expected payoff at the current, possibly inaccurate score vector. -/
def forecast (T : ReducedTree S) (B : Menu T.support → PhysicalMenu I)
    (f : Valuation I) (β : Sensitivity) (v : Valuation I) : ℝ :=
  ∑ w, T.parameters.mass w * ∑ i ∈ (B w).val, logit β v (B w).val i * f i

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem forecast_limit {z : ℕ → Valuation I} (hz : Tendsto z atTop (𝓝 f))
    (B : Menu T.support → PhysicalMenu I) (β : Sensitivity) :
    Tendsto (fun n => forecast T B f β (z n)) atTop (𝓝 (assessed T B f β)) := by
  unfold forecast assessed
  refine tendsto_finsetSum _ fun w _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((hasFDerivAt_logit β f (B w).val i).continuousAt.tendsto.comp hz).mul_const (f i)

/-- Heterogeneous priors and arbitrary real initial scores are allowed.
All limits are on the same event at the specified finite sensitivity. -/
theorem ScoreSampling.learn (h : ScoreSampling T B R Y P β κ v₀)
    (cover : ∀ i, ∃ w, i ∈ (B w).val)
    (hm : RewardMoments (experiment T B f) R M₂) :
    ∀ᵐ x ∂P,
      (∀ i, Tendsto (fun n => visitsBefore (fun j => (Y j x).2.1) n i) atTop atTop) ∧
      Tendsto (fun n => valueAtHistory κ v₀ (past Y n x)) atTop (𝓝 f) ∧
      Tendsto (fun n => forecast T B f β (valueAtHistory κ v₀ (past Y n x)))
        atTop (𝓝 (assessed T B f β)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (Y k x).2.2) / n)
        atTop (𝓝 (assessed T B f β)) := by
  let z (n : ℕ) (u : ℕ → Observation I) := u n
  let E (u : ℕ → Observation I) :=
    (∀ i, Tendsto (fun n => visitsBefore (fun j => (u j).2.1) n i) atTop atTop) ∧
    Tendsto (fun n => valueAtHistory κ v₀ (past z n u)) atTop (𝓝 f) ∧
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (u k).2.2) / n)
      atTop (𝓝 (assessed T B f β))
  have hz (n : ℕ) : Measurable (z n) := measurable_pi_apply _
  have he : MeasurableSet {u | E u} := by
    simp only [E,ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_tendsto atTop (fun n =>
        measurable_visitsBefore_of_past (fun j u => (z j u).2.1) i n (fun j _ => (hz j).snd.fst))
    · exact measurableSet_tendsto (𝓝 f) (fun n =>
        (measurable_valueAtHistory κ v₀ n).comp (measurable_past hz n))
    · exact measurableSet_tendsto (𝓝 (assessed T B f β)) (fun n =>
        (Finset.measurable_fun_sum (Finset.range n) fun k _ => (hz k).snd.snd).div_const _)
  have ht : ∀ᵐ x ∂P, E (fun k => Y k x) := by
    refine h.transfer f he ?_
    intro X hx
    have active (i : I) : i ∈ (experiment T B f).activeLabels := by
      obtain ⟨w,hi⟩ := cover i
      exact label_active T B f i w hi
    filter_upwards [hx.boundednessAndSampling hm active,evaluates cover hx hm] with x hb hv
    refine ⟨hb.2.2.1,?_,hv.2⟩
    exact hv.1.congr fun n => (valueAtHistory_past κ v₀ (observed (experiment T B f) X) n x).symm
  filter_upwards [ht] with x hx
  exact ⟨hx.1,hx.2.1,forecast_limit hx.2.1 B β,hx.2.2⟩

end CQL.MenuScores
