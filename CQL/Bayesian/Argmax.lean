module

public import CQL.Bayesian.Bonuses
public import CQL.Bayesian.LongRun

/-!
# Myopic learning with and without a recommendation bonus

The unperturbed result gives eventual strict optimality in every menu.
For mixed equilibria the positive bonus is fixed before the prior
neighborhood is chosen. It never enters the observed reward.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {T : ReducedTree S} (D : Model T Y)

theorem pure_learning (φ : Selector T.support)
    [MeasurableSpace (Draw (independent (pureProfile φ)) Y)]
    [MeasurableSingletonClass (Draw (independent (pureProfile φ)) Y)]
    (hv : IsVE T (D.value (pureProfile φ)) (pureProfile φ))
    (hs : MenuWiseStrict T.support (D.value (pureProfile φ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (∃ b P, PositiveShapes b ∧ ProductPrior b P ∧
        concentrated P (D.pool (pureProfile φ)) δ) ∧
      ∃ E, MeasurableSet E ∧
        1 - ε < (D.experiment (independent (pureProfile φ))).stream.real E ∧
        ∀ b P, PositiveShapes b → ProductPrior b P →
          concentrated P (D.pool (pureProfile φ)) δ →
        ∀ x ∈ E, (∃ v, D.Myopic b 0 x v) ∧
          ∀ v, D.Myopic b 0 x v →
            (∀ k, v k = (φ (x k).1).val) ∧
            (∀ᶠ k in atTop, IsStrictSelector T.support (D.values b x v k) φ) ∧
            Tendsto (D.values b x v) atTop (𝓝 (D.value (pureProfile φ))) := by
  have hg := D.pure_strict φ ((D.menu_strict φ).mpr ⟨hv,hs⟩)
  have hm := (pure_marginals φ).2
  obtain ⟨δ,hd,hδ,E,hE,hp,he⟩ := hg.learn hm hε
  refine ⟨δ,hd,hδ,E,hE,hp,fun b P hb hP hz x hx => ?_⟩
  obtain ⟨hu,hv'⟩ := he b P hb hP hz x hx
  refine ⟨hu,fun v hv'' => ?_⟩
  obtain ⟨hf,ht,_⟩ := hv' v hv''
  refine ⟨fun k => ?_,?_,ht⟩
  · rw [hf,intended,prescribed,pure_signal hm]
  · filter_upwards [hg.eventual_strict ht] with k hk
    simpa [IsStrictSelector,pure_signal hm (x k).2.1,bonus] using hk (x k).2.1

theorem mixed_learning (σ : ChoiceProfile T.support)
    [MeasurableSpace (Draw (independent σ) Y)]
    [MeasurableSingletonClass (Draw (independent σ) Y)]
    (hv : IsVE T (D.value σ) σ) {τ : ℝ} (hτ : 0 < τ) :
    let α := independent σ
    iIndepFun (fun (k : ℕ) (x : ℕ → Draw α Y) => x k) (D.experiment α).stream ∧
      (∀ f : Menu T.support → α.Live → ℝ,
        ∑ d : Draw α Y, (D.experiment α).mass d * f d.1 d.2.1 =
          ∑ ω, T.parameters.mass ω * ∑ z : α.Live, α.liveLaw.mass z * f ω z) ∧
      (∀ ω s, ∑ z : α.Live, α.liveLaw.mass z *
        (if (z.val ω).val = s then 1 else 0) = σ.val ω s) ∧
      (∀ (z : α.Live) (ω : Menu T.support) (s : S), bonus τ z.val ω s ∈ ({0,τ} : Set ℝ)) ∧
      ∀ ε > 0, ∃ δ > 0, (∃ b P, PositiveShapes b ∧ ProductPrior b P ∧
        concentrated P (D.pool σ) δ) ∧
      ∃ E, MeasurableSet E ∧ 1 - ε < (D.experiment α).stream.real E ∧
        ∀ b P, PositiveShapes b → ProductPrior b P → concentrated P (D.pool σ) δ →
        ∀ x ∈ E, (∃ v, D.Myopic b τ x v) ∧
          ∀ v, D.Myopic b τ x v →
            v = intended x ∧ Tendsto (D.values b x v) atTop (𝓝 (D.value σ)) ∧
            ∀ ω s, Tendsto (shares x v ω s) atTop (𝓝 (σ.val ω s)) := by
  have hm := independent_marginals σ
  refine ⟨(D.experiment _).iid,D.experiment_fixed _,signal_marginals hm,?_,
    fun _ hε => (D.signal_strict hm hv hτ).learn hm hε⟩
  intro z ω s
  unfold bonus
  split <;> simp

end CQL.Bayesian.Model
