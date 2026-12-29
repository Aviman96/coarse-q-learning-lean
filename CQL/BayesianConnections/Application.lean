module

public import CQL.BayesianConnections.Coupling
public import CQL.BayesianConnections.Strict
public import CQL.BayesianConnections.Signal

/-!
# Purification of any valuation equilibrium by small known bonuses

December §6, line 1859 and Appendix H, lines 9205–9225, 9330–9406.
The signal law depends on the specified VE. The bonus is fixed before
the concentration radius is chosen. Every part of the learning conclusion
holds on one event for this experiment. No logit limit is taken here.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CQL.BayesianConnections
open Bayesian Bayesian.Model

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {T : ReducedTree S} (D : Model T Y)
    {σ : ChoiceProfile T.support} {v : Valuation S}

/-- Every positive bonus size works. The recommended class already
maximizes base payoff at the fitted model, so following is the unique
optimal contingent plan there. Along the actual path only the unbonused
reward is entered into the harmonic statistic. -/
theorem purification (hv : IsVE T v σ) {τ : ℝ} (hτ : 0 < τ) :
    let α := independent σ
    letI : MeasurableSpace (Draw α Y) := ⊤
    letI : MeasurableSpace α.Live := ⊤
    letI : MeasurableSpace (Menu T.support × (S → Y)) := ⊤
    let P := (D.experiment α).stream
    let Z := fun (x : ℕ → Draw α Y) k => (x k).2.1
    let W := fun (x : ℕ → Draw α Y) k => ((x k).1,(x k).2.2)
    Marginals α σ ∧ P.map Z = α.liveLaw.stream ∧ P.map W = (environment D).stream ∧
    IndepFun Z W P ∧ iIndepFun (fun k x => Z x k) P ∧
    (∀ ω s, ∑ z : α.Live, α.liveLaw.mass z *
      (if (z.val ω).val = s then 1 else 0) = σ.val ω s) ∧
    (∀ (z : α.Live) (ω : Menu T.support) (s : S), bonus τ z.val ω s ∈ ({0,τ} : Set ℝ)) ∧
    (∀ F : Contingent α, F ≠ follow α →
      D.augmentedUtility α (D.pool σ) τ F < D.augmentedUtility α (D.pool σ) τ (follow α)) ∧
    ∀ ε > 0, ∃ δ > 0,
      (∃ a Q, PositiveShapes a ∧ ProductPrior a Q ∧ concentrated Q (D.pool σ) δ) ∧
      ∃ E, MeasurableSet E ∧ 1 - ε < P.real E ∧
        ∀ a Q (ha : PositiveShapes a), ProductPrior a Q →
          concentrated Q (D.pool σ) δ → ∀ x ∈ E,
          Argmax D ha τ x (D.policy a τ x) ∧
          ∀ u, Argmax D ha τ x u →
            u = intended x ∧ Tendsto (path D ha x u) atTop (𝓝 v) ∧
            ∀ ω s, Tendsto (shares x u ω s) atTop (𝓝 (σ.val ω s)) := by
  obtain rfl := D.value_unique hv
  let α := independent σ
  let : MeasurableSpace (Draw α Y) := ⊤
  let : MeasurableSpace α.Live := ⊤
  let : MeasurableSpace (Menu T.support × (S → Y)) := ⊤
  obtain ⟨hz,hw,hi,ht⟩ := signal_process D α
  have hm := independent_marginals σ
  obtain ⟨_,_,hr,hb,hl⟩ := D.mixed_learning σ hv hτ
  refine ⟨hm,hz,hw,hi,ht,hr,hb,?_,?_⟩
  · intro F hF
    obtain ⟨_,_,_,hp,hg⟩ := D.contingent_gap hm hv τ hτ F hF
    exact sub_pos.mp (hp.trans_le hg)
  intro ε hε
  obtain ⟨δ,hd,hδ,E,hE,hp,he⟩ := hl ε hε
  refine ⟨δ,hd,hδ,E,hE,hp,fun a Q ha hQ hc x hx =>
    ⟨(argmax_iff D x _ ha τ).mpr (D.myopic_policy a τ x),fun u hu => ?_⟩⟩
  rw [← path_eq D x u ha]
  exact (he a Q ha hQ hc x hx).2 u ((argmax_iff D x u ha τ).mp hu)

end CQL.BayesianConnections
