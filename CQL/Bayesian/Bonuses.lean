module

public import CQL.Bayesian.Control

/-!
# Realized posterior with a separately known signal bonus

Selection of a class reveals exactly one base reward. The likelihood of
the observed finite record has no factors from unobserved table entries.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open MeasureTheory
open scoped ENNReal

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    {T : ReducedTree S} {D : Model T Y} {α : Law (Selector T.support)}
    {a : S → Y → ℝ} {τ : ℝ} {x : ℕ → Draw α Y} {u : ℕ → S}

def Myopic.observation (h : D.Myopic a τ x u) (k : ℕ) : Observation T Y α.Live :=
  ((x k).2.1,⟨(x k).1,⟨u k,(h k).1⟩⟩,(x k).2.2 (u k))

def Myopic.history (h : D.Myopic a τ x u) (k : ℕ) :=
  (List.range k).map h.observation

theorem Myopic.realized_record (h : D.Myopic a τ x u) (k : ℕ) :
    (h.history k).map chosen = record x u k := by
  rw [history,List.map_map]
  rfl

theorem Myopic.posterior [Nonempty Y] (h : D.Myopic a τ x u)
    {P : Measure (S → Y → ℝ)} (ha : PositiveShapes a) (hp : ProductPrior a P) (k : ℕ) :
    let l := h.history k
    ∃ Q, ProductPrior (post a (record x u k)) Q ∧
      (0 < ∫⁻ q, D.dataLikelihood α.liveWeights l q ∂P) ∧
      (∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ q, D.dataLikelihood α.liveWeights l q * f q ∂P) /
          (∫⁻ q, D.dataLikelihood α.liveWeights l q ∂P) = ∫⁻ q, f q ∂Q) ∧
      (∀ s, D.values a x u k s = ∫ q, weighted D.reward q s ∂Q) ∧
      Maximizes T.support (fun s => (∫ q, weighted D.reward q s ∂Q) +
        bonus τ (x k).2.1.val (x k).1 s) (x k).1 (u k) := by
  obtain ⟨Q,hQ,_,hpos,he,hm⟩ := D.exact_posterior α.liveWeights ha hp (h.history k)
  rw [h.realized_record] at hQ hm
  have hv (s : S) : D.values a x u k s = ∫ q, weighted D.reward q s ∂Q := by
    rw [values,hm,harmonic _ _ ha]
  refine ⟨Q,hQ,hpos,he,hv,?_⟩
  simp_rw [← hv]
  exact h k

end CQL.Bayesian.Model
