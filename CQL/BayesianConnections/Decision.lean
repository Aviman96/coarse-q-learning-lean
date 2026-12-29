module

public import CQL.BayesianConnections.History
public import CQL.Bayesian.Argmax

/-!
# Argmax decisions on the harmonic path

December Appendix H, lines 9120–9155 and 9330–9360. A potential
outcome table is a sampling device. The actual history contains only
the reward at the chosen class. The known bonus affects choice only.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace CQL.BayesianConnections
open Bayesian Bayesian.Model

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} {a : S → Y → ℝ}
    (x : ℕ → Draw α Y) (u : ℕ → S)

def baseReward (D : Model T Y) (x : ℕ → Draw α Y) (u : ℕ → S) (k : ℕ) :=
  D.reward ((x k).2.2 (u k))

variable [DecidableEq Y]

/-- At every date, equal realized histories, current menus and signals
force the same choice for the fixed tie resolution. Even past potential
rewards at unchosen classes may differ. -/
theorem observed_choice (a : S → Y → ℝ) (τ : ℝ) (x' : ℕ → Draw α Y) (k : ℕ)
    (h : record x (D.policy a τ x) k = record x' (D.policy a τ x') k)
    (hm : (x k).1 = (x' k).1) (hz : (x k).2.1 = (x' k).2.1) :
    D.policy a τ x k = D.policy a τ x' k := by
  have he := (D.played_eq a τ x k).trans (h.trans (D.played_eq a τ x' k).symm)
  simp only [policy,pick,he,hm,hz]

variable [Nonempty Y] (ha : PositiveShapes a)

def path (D : Model T Y) {a : S → Y → ℝ} (ha : PositiveShapes a)
    (x : ℕ → Draw α Y) (u : ℕ → S) :=
  learningValuation ⟨shapeMass a,ha.mass⟩ (prediction D.reward a) u (baseReward D x u)

def Argmax (D : Model T Y) {a : S → Y → ℝ} (ha : PositiveShapes a) (τ : ℝ)
    (x : ℕ → Draw α Y) (u : ℕ → S) : Prop :=
  ∀ k, Maximizes T.support
    (fun s => path D ha x u k s + bonus τ (x k).2.1.val (x k).1 s) (x k).1 (u k)

theorem path_eq : D.values a x u = path D ha x u := by
  funext k
  exact finite_mean ⟨shapeMass a,ha.mass⟩ (prediction D.reward a) u D.reward ha
    (fun _ => ⟨rfl,rfl⟩) (fun j => (x j).2.2 (u j)) k

theorem argmax_iff (τ : ℝ) :
    Argmax D ha τ x u ↔ D.Myopic a τ x u := by
  unfold Argmax Myopic score
  rw [path_eq D x u ha]

/-- At every prefix, choosing an entire plan ex ante is equivalent
to optimizing separately after seeing a menu. With recommendations,
the optimization is separate for every signal-menu pair. -/
theorem plan_at_prefix (τ : ℝ) (k : ℕ) :
    let q := forecast (post a (record x u k)) (ha.post _)
    (∀ φ, D.Optimal q φ ↔ ∀ ω, Maximizes T.support (path D ha x u k) ω (φ ω).val) ∧
    ∀ F : Contingent α, (∀ G, D.augmentedUtility α q τ G ≤ D.augmentedUtility α q τ F) ↔
      ∀ (z : α.Live) (ω : Menu T.support) s, s ∈ ω.val →
        path D ha x u k s + bonus τ z.val ω s ≤
          path D ha x u k (F z ω).val + bonus τ z.val ω (F z ω).val := by
  rw [← path_eq D x u ha]
  simp only [optimal_iff,separable,payoff,forecast_value,values,iff_self,implies_true,and_self]

/-- A measurable implementation exists on the entire sample space. -/
theorem implementation [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]
    [MeasurableSpace S] (τ : ℝ) :
    (∀ k, Measurable (fun z : ℕ → Draw α Y => D.policy a τ z k)) ∧
      ∀ z : ℕ → Draw α Y, Argmax D ha τ z (D.policy a τ z) :=
  ⟨D.measurable_policy a τ, fun z => (argmax_iff D z _ ha τ).mpr (D.myopic_policy a τ z)⟩

/-- Bayes' formula for the observed menu, signal, decision and base
payoff. Every optimal tie resolution obeys the same posterior identity
at its own realized prefix. -/
theorem observed_posterior (τ : ℝ) (hu : Argmax D ha τ x u)
    {P : Measure (S → Y → ℝ)} (hP : ProductPrior a P) (k : ℕ) :
    let l := ((argmax_iff D x u ha τ).mp hu).history k
    let L := D.dataLikelihood α.liveWeights l
    ∃ Q, ProductPrior (post a (record x u k)) Q ∧
      (0 < ∫⁻ q, L q ∂P) ∧
      (∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ q, L q * f q ∂P) / (∫⁻ q, L q ∂P) = ∫⁻ q, f q ∂Q) ∧
      (∀ s, path D ha x u k s = ∫ q, weighted D.reward q s ∂Q) ∧
      Maximizes T.support (fun s => (∫ q, weighted D.reward q s ∂Q) +
        bonus τ (x k).2.1.val (x k).1 s) (x k).1 (u k) := by
  rw [← path_eq D x u ha]
  exact ((argmax_iff D x u ha τ).mp hu).posterior ha hP k

end CQL.BayesianConnections
