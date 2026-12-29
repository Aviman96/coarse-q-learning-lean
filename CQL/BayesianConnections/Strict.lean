module

public import CQL.BayesianConnections.Decision
public import CQL.BayesianConnections.Equilibrium

/-!
# Unperturbed adherence and strict valuation equilibria

December §6, line 1859, Appendix H, lines 9190–9203 and 9300–9328.
The discrete experiment for a pure plan carries a constant signal.
Strictness refers only to the unique maximizing class in each menu.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.BayesianConnections
open Bayesian Bayesian.Model

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {T : ReducedTree S} (D : Model T Y)

/-- Eventual adherence with positive probability forces a VE.
A finite initial deviation is allowed. -/
theorem adherence (φ : Selector T.support) {a : S → Y → ℝ} (ha : PositiveShapes a)
    (hp : let α := independent (pureProfile φ)
          letI : MeasurableSpace (Draw α Y) := ⊤
          0 < (D.experiment α).stream
            {x | ∃ u, Argmax D ha 0 x u ∧ ∀ᶠ k in atTop, u k = (φ (x k).1).val}) :
    IsVE T (D.value (pureProfile φ)) (pureProfile φ) ∧
      ∀ α, Marginals α (pureProfile φ) → D.BerkNash α ∧ D.StronglyUniform α := by
  let : MeasurableSpace (Draw (independent (pureProfile φ)) Y) := ⊤
  have hv : IsVE T (D.value (pureProfile φ)) (pureProfile φ) := by
    refine eventual_plan (D := D) (pure_marginals φ).2 ha ?_
    simp_rw [← argmax_iff D _ _ ha 0]
    exact hp
  exact ⟨hv,((correspondence D _ _).2.mp hv).2⟩

/-- A common measurable event works for every concentrated prior and
every optimal tie resolution. Eventually the valuation strictly selects
the target plan even in menus other than the one currently drawn. -/
theorem strict_stability {v : Valuation S} (hv : v ∈ veSet T)
    (hs : MenuWiseStrict T.support v) :
    ∃ φ, IsStrictSelector T.support v φ ∧ IsVE T v (pureProfile φ) ∧
      let α := independent (pureProfile φ)
      letI : MeasurableSpace (Draw α Y) := ⊤
      (∀ z : α.Live, z.val = φ) ∧
      ∀ ε > 0, ∃ δ > 0,
        (∃ a P, PositiveShapes a ∧ ProductPrior a P ∧ concentrated P (D.pool (pureProfile φ)) δ) ∧
        ∃ E, MeasurableSet E ∧ 1 - ε < (D.experiment α).stream.real E ∧
          ∀ a P (ha : PositiveShapes a), ProductPrior a P →
            concentrated P (D.pool (pureProfile φ)) δ → ∀ x ∈ E,
            Argmax D ha 0 x (D.policy a 0 x) ∧
            ∀ u, Argmax D ha 0 x u →
              (∀ k, u k = (φ (x k).1).val) ∧
              (∀ᶠ k in atTop, IsStrictSelector T.support (path D ha x u k) φ) ∧
              Tendsto (path D ha x u) atTop (𝓝 v) := by
  obtain ⟨σ,hσ⟩ := hv
  obtain ⟨φ,hφ⟩ := (menuWiseStrict_iff_exists_strictSelector _ _).mp hs
  obtain rfl := (hφ.greedy_iff σ).mp hσ.1
  obtain rfl := D.value_unique hσ
  refine ⟨φ,hφ,hσ,pure_signal (pure_marginals φ).2,?_⟩
  let : MeasurableSpace (Draw (independent (pureProfile φ)) Y) := ⊤
  intro ε hε
  obtain ⟨δ,hd,hδ,E,hE,hp,he⟩ := D.pure_learning φ hσ hs hε
  refine ⟨δ,hd,hδ,E,hE,hp,fun a P ha hP hz x hx =>
    ⟨(argmax_iff D x _ ha 0).mpr (D.myopic_policy a 0 x),fun u hu => ?_⟩⟩
  rw [← path_eq D x u ha]
  exact (he a P ha hP hz x hx).2 u ((argmax_iff D x u ha 0).mp hu)

end CQL.BayesianConnections
