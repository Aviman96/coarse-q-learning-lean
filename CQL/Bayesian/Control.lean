module

public import CQL.Bayesian.Utility

/-!
# The first deviation argument

Only decisions on the observed path enter the definition of a myopic
trajectory. Every choice that breaks ties in an allowed way is covered.
The conclusion also gives the unique actual trajectory on the good event.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open Filter MeasureTheory Set
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}
    {a : S → Y → ℝ} {x : ℕ → Draw α Y} {τ : ℝ}

def score (a : S → Y → ℝ) (τ : ℝ) (x : ℕ → Draw α Y) (u : ℕ → S) (k : ℕ) (s : S) :=
  D.values a x u k s + bonus τ (x k).2.1.val (x k).1 s

def Myopic (a : S → Y → ℝ) (τ : ℝ) (x : ℕ → Draw α Y) (u : ℕ → S) : Prop :=
  ∀ k, Maximizes T.support (D.score a τ x u k) (x k).1 (u k)

theorem score_congr {u w : ℕ → S} {k : ℕ} (h : ∀ i < k, u i = w i) :
    D.score a τ x u k = D.score a τ x w k := by
  funext s
  rw [score,score,values,values,record_congr h]

variable {D}

theorem first_deviation
    (hg : ∀ k s, s ∈ (x k).1.val → s ≠ intended x k →
      D.score a τ x (intended x) k s < D.score a τ x (intended x) k (intended x k)) :
    D.Myopic a τ x (intended x) ∧ ∀ u, D.Myopic a τ x u → u = intended x := by
  constructor
  · intro k
    refine ⟨((x k).2.1.val (x k).1).property,fun s hs => ?_⟩
    rcases eq_or_ne s (intended x k) with he|he
    · exact le_of_eq (congrArg _ he)
    · exact (hg k s hs he).le
  intro u hu
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hn
    have hc := (hu k).2 (intended x k) ((x k).2.1.val (x k).1).property
    rw [D.score_congr ih] at hc
    exact (hg k (u k) (hu k).1 hn).not_ge hc

variable [Nonempty Y] [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]

theorem strictPlan.assurance (hg : D.strictPlan α σ τ) (h : Marginals α σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E, MeasurableSet E ∧ 1 - ε < (D.experiment α).stream.real E ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b P, PositiveShapes b → ProductPrior b P →
        concentrated P (D.pool σ) δ → ∀ y ∈ E, D.Typical σ y ∧
          D.Myopic b τ y (intended y) ∧ ∀ u, D.Myopic b τ y u → u = intended y := by
  obtain ⟨u,hu,hm⟩ := hg.margin
  obtain ⟨N,E,hE,hp,hx⟩ := D.assure h hε hu
  have hc := D.ceiling_nonneg σ α
  have hk : 0 < N * D.ceiling σ α / u + 1 := by positivity
  refine ⟨E,hE,hp,?_⟩
  filter_upwards [D.forecast_control σ hk hu] with δ hd
  intro b P hb hP hz y hy
  obtain ⟨ht,ht'⟩ := hx y hy
  refine ⟨ht,first_deviation fun k => hm (y k).2.1 (y k).1 _ ?_⟩
  exact fun s => ht.control h hu hb ht' (hd b P hb hP hz) s k

end CQL.Bayesian.Model
