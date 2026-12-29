module

public import CQL.Bayesian.PriorSupport
public import CQL.Bayesian.Approximation
public import CQL.Bayesian.Subexponential

/-!
# Support and dense positivity of induced models

The parameter sets are closed products of simplexes. The same
calculation applies to the model of contingent plans on live signals.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set Metric Filter
variable {S Y : Type*} [Fintype S] [Fintype Y]

structure Induced {B : Type*} [MetricSpace B] [MeasurableSpace B]
    (P : Measure B) (d : ℝ) (M : Set B) (positive : B → Prop) : Prop where
  compact : IsCompact M
  support : P.support = M
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ M, ∀ r : ℝ, 0 < r → r ≤ 1 →
    C * r ^ d ≤ P.real (ball x r)
  approximation : ∀ x ∈ M, ∀ r : ℝ, 0 < r → ∃ y ∈ M, positive y ∧ dist y x < r

theorem Induced.uniform {B : Type*} [MetricSpace B] [MeasurableSpace B]
    {P : Measure B} {d : ℝ} {M : Set B} {positive : B → Prop}
    (h : Induced P d M positive) {K : ℝ} (hK : 0 < K) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ M, b ≤ P.real (ball x (K/n)) * Real.exp n := by
  obtain ⟨C,hC,hb⟩ := h.bound
  filter_upwards [mass_limit P (fun x : M => ball x.val) hC hK
    (d := d) (fun x => hb _ x.property) b] with n hn
  exact fun x hx => hn ⟨x,hx⟩

theorem thick_map {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    [Nonempty Y] [DecidableEq Y] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}
    (ha : PositiveShapes a) (hp : ProductPrior a P)
    {f : (S → Y → ℝ) → B} (hf : LipschitzWith 1 f) {positive : B → Prop}
    (h : ∀ q : S → Law Y, (∀ i j, 0 < (q i).mass j) → positive (f (weights q))) :
    Induced (P.map f) (exponent a) (f '' range weights) positive := by
  refine ⟨compact_weights.image hf.continuous,prior_support ha hp hf,?_,?_⟩
  · obtain ⟨C,hC,hb⟩ := inherited ha hp hf
    refine ⟨C,hC,?_⟩
    rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    exact hb q
  · rintro _ ⟨_,⟨q,rfl⟩,rfl⟩ r hr
    obtain ⟨p,hp',hd⟩ := dense_positive q hr
    refine ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,h p hp',?_⟩
    exact (hf.dist_le_mul _ _).trans_lt (by simpa using hd)

variable [DecidableEq S] {T : ReducedTree S} (D : Model T Y)
    [Nonempty Y] [DecidableEq Y] {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

theorem thick_laws (ha : PositiveShapes a) (hp : ProductPrior a P) :
    Induced (P.map (lawMap D)) (exponent a) (lawMap D '' range weights)
      (fun p => ∀ φ j, 0 < p φ j) :=
  thick_map ha hp (lawMap_lipschitz D) fun _ h _ j =>
    mul_pos (D.subjective.property.1 j.1) (h _ _)

theorem thick_signals (α : Law (Selector T.support)) (ha : PositiveShapes a)
    (hp : ProductPrior a P) :
    Induced (P.map (signalMap D α)) (exponent a) (signalMap D α '' range weights)
      (fun p => ∀ F j, 0 < p F j) :=
  thick_map ha hp (signalMap_lipschitz D α) fun _ h _ j =>
    mul_pos j.1.property (mul_pos (D.subjective.property.1 j.2.1) (h _ _))

end CQL.Bayesian.Thickness
