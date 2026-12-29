module

public import CQL.MenuScores.Expectations
public import CQL.MenuScores.Policy

/-!
# Comparing the two conditioning schemes

December 24, §5.2, lines 1807–1823, physical page 41. For logit
learning take calendar time to infinity at each fixed finite sensitivity
before taking sensitivity to infinity. Direct evaluation of complete
plans also attains the oracle along a single path (direct_oracle).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.MenuScores
open Probability Cycling.Robust.Attainment.Sampling
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem sizes :
    Fintype.card (Incidence T.support) = (∑ w : Menu T.support, w.val.card) ∧
    Fintype.card (Incidence T.support) ≤ Fintype.card S * 2 ^ (Fintype.card S - 1) ∧
    Fintype.card (ClassRanking S) = Nat.factorial (Fintype.card S) ∧
    (5 ≤ Fintype.card S → Fintype.card S * 2 ^ (Fintype.card S - 1) <
      Fintype.card (ClassRanking S)) := by
  rw [coordinates,ranking_count]
  exact ⟨rfl,storage _,rfl,comparison _⟩

/-- For any nonempty finite class type the upper bound is attainable. -/
theorem maximum_storage (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    ∃ H : MenuSupport S, (∀ w : Finset S, w.Nonempty → w ∈ H.menus) ∧
      Fintype.card (Incidence H) = Fintype.card S * 2 ^ (Fintype.card S - 1) := by
  let U := (Finset.univ : Finset (Finset S)).filter Finset.Nonempty
  have hall (w : Finset S) (hw : w.Nonempty) : w ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
  let H : MenuSupport S := {
    menus := U
    support_ne := ⟨Finset.univ,hall _ Finset.univ_nonempty⟩
    menu_ne := fun _ h => (Finset.mem_filter.mp h).2
    covers := fun s => ⟨{s},hall _ (Finset.singleton_nonempty _),Finset.mem_singleton_self _⟩
  }
  exact ⟨H,hall,(coordinates H).trans (full_storage H hall)⟩

/-- Missing even one nonempty menu removes at least one incidence. -/
theorem full_iff (H : MenuSupport S) :
    Fintype.card (Incidence H) = Fintype.card S * 2 ^ (Fintype.card S - 1) ↔
      ∀ w : Finset S, w.Nonempty → w ∈ H.menus := by
  refine ⟨?_,fun h => (coordinates H).trans (full_storage H h)⟩
  intro he w hw
  by_contra hn
  let G : MenuSupport S := {
    menus := insert w H.menus
    support_ne := Finset.insert_nonempty _ _
    menu_ne := fun v h => (Finset.mem_insert.mp h).elim (fun e => e.symm ▸ hw)
      (H.menu_ne v)
    covers := fun s => by
      obtain ⟨u,hu,hs⟩ := H.covers s
      exact ⟨u,Finset.mem_insert_of_mem hu,hs⟩
  }
  have card (K : MenuSupport S) :
      Fintype.card (Incidence K) = ∑ u ∈ K.menus, u.card :=
    (coordinates K).trans (Finset.sum_attach K.menus Finset.card)
  have bound := (coordinates G).trans_le (storage G)
  rw [card G, ← he, card H] at bound
  change (∑ u ∈ insert w H.menus, u.card) ≤ _ at bound
  rw [Finset.sum_insert hn] at bound
  exact (lt_add_of_pos_left _ (Finset.card_pos.mpr hw)).not_ge bound

theorem welfare_limits :
    Tendsto (assessed T cell T.parameters.payoff) atTop (𝓝 (menuWelfare T)) ∧
    Tendsto (assessed T (allPlans T) (rankingWelfare T)) atTop (𝓝 (coarseWelfare T)) := by
  refine ⟨?_,direct_limit _⟩
  exact (efficient T).congr fun β => (separate_value T β).symm

theorem experiments [MeasurableSpace (Incidence T.support)]
    [MeasurableSingletonClass (Incidence T.support)] [MeasurableSpace (ClassRanking S)]
    [MeasurableSingletonClass (ClassRanking S)] (R : RewardLaws (Incidence T.support))
    (β : Sensitivity) :
    (∀ κ v₀, ∃ X : Draws (Space (Incidence T.support)) (Incidence T.support)
        (Incidence T.support), ObjectiveSampling (separate T) R X (law _) β κ v₀) ∧
    (∀ κ v₀, ∃ X : Draws (Space (ClassRanking S)) (ClassRanking S) (ClassRanking S),
        ObjectiveSampling (direct T) (planRewards T R) X (law _) β κ v₀) :=
  ⟨realizes T cell _ R β,realizes T (allPlans T) _ _ β⟩

variable {T} [MeasurableSpace (Incidence T.support)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws (Incidence T.support)} {X : Draws Ω (Incidence T.support) (Incidence T.support)}
  {κ : Prior (Incidence T.support)} {v₀ : Valuation (Incidence T.support)}
  {β : Sensitivity} {M₂ : ℝ}

theorem menu_evaluation (h : ObjectiveSampling (separate T) R X P β κ v₀)
    (hm : RewardMoments (separate T) R M₂) :
    ∀ᵐ x ∂P,
      (∀ k, X.menu k x = cell (X.choice k x).1 ∧ X.arm k x = X.choice k x) ∧
      (∀ i, Tendsto (fun n => visitsBefore (fun j => X.choice j x) n i) atTop atTop) ∧
      Tendsto (fun n => pathValue X κ v₀ n x) atTop (𝓝 T.parameters.payoff) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x) / n)
        atTop (𝓝 (informed T β)) := by
  have full : ∀ i, i ∈ (separate T).activeLabels :=
    fun i => label_active T cell T.parameters.payoff i i.1 ((member _ _).mpr rfl)
  filter_upwards [actually_sampled h,h.boundednessAndSampling hm full,evaluates covered h hm]
    with x hx hb he
  rw [separate_value] at he
  exact ⟨hx,hb.2.2.1,he⟩

/-- Evaluate rankings by picking before the menu and observing one response.
The exogenous menu distribution and the unchanged within-class rule enter
the fresh law of the selected plan. Scores, expected averages and actual
calendar welfare converge on one event. The oracle is that of F.1. -/
theorem direct_oracle {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)
    [MeasurableSpace (ClassRanking D.ActiveClass)] [MeasurableSingletonClass (ClassRanking D.ActiveClass)]
    (R : RewardLaws A) (hm : RewardMoments D R M₂) (κ : Prior (ClassRanking D.ActiveClass))
    (v₀ : Valuation (ClassRanking D.ActiveClass)) :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace (Space (ClassRanking D.ActiveClass))))
      (z : ℕ → Space (ClassRanking D.ActiveClass) → ClassRanking D.ActiveClass)
      (r : ℕ → Space (ClassRanking D.ActiveClass) → ℝ),
      Evaluation F (law _) (planRewards D.reducedTree (conditionalRewards D R)) κ v₀ z r ∧
      (∀ k, HasStepLaw (law _) (F k) (r k)
        (fun x => ∑ w, fiberLaw D R (chosen D.reducedTree (z k x) w))) ∧
      ∀ᵐ x ∂law (ClassRanking D.ActiveClass),
        (∀ a, Tendsto (fun k => visitsBefore (fun j => z j x) k a) atTop atTop) ∧
        Tendsto (learningValuation κ v₀ (fun k => z k x) (fun k => r k x))
          atTop (𝓝 (rankingWelfare D.reducedTree)) ∧
        Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, rankingWelfare D.reducedTree (z k x)) / n)
          atTop (𝓝 (coarseWelfare D.reducedTree)) ∧
        Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, r k x) / n)
          atTop (𝓝 (coarseWelfare D.reducedTree)) := by
  let : Nonempty (ClassRanking D.ActiveClass) := ⟨Fintype.equivFin _⟩
  obtain ⟨F,z,r,h⟩ := evaluation_exists (planRewards D.reducedTree (conditionalRewards D R)) κ v₀
  refine ⟨F,z,r,h,?_,online_oracle _ h (separate_moments D R hm)⟩
  intro k
  simp only [plan_law]
  exact h.draw k

end CQL.MenuScores
