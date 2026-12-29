module

public import CQL.Embedding.Family
public import CQL.Embedding.SamplingTransfer

/-!
# Consequences on the enlarged fixed support

December 24, Corollary E.3 and the transfer in its proof. The first
family theorem is unconditional. The second isolates the three-class
periodic-limit implications, with one common neighborhood and threshold.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Embedding
open Cycling Probability
universe w

variable {k : ℕ}

/-- The assertion concerns actual harmonic observations for each fixed
positive prior and finite initial valuation. Exclusion is in joint space. -/
def Variation (p : Table k) (β : Sensitivity) : Prop :=
  ∀ {Ω : Type w} [MeasurableSpace Ω] [MeasurableSpace (Cell k)] {X : PhysicalDraws Ω k}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior (Labels k)} {v₀ : Valuation (Labels k)},
    ObjectiveSampling (A := Cell k) (Objective.canonical (enlarged p)) (Objective.rewards (enlarged p))
      X P β κ v₀ →
    ∀ᵐ x ∂P, Robust.ObservableVariation (enlarged p) β (observedPair X κ v₀ x) ∧
      ∀ v, IsSVE (enlarged p) β v →
        (v, propensity (enlarged p) β v) ∉ subsequentialLimits (observedPair X κ v₀ x)

/-- A single three-class neighborhood works for every finite number of
extra singleton classes. There is no lower bound on their positive masses. -/
theorem uniform_variation :
    ∃ U : Set Robust.Θ, IsOpen U ∧ Robust.plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ k : ℕ, ∀ p : Table k, core p ∈ U → ∀ β ≥ b,
        (∃! v, IsSVE (enlarged p) β v) ∧
        (∀ v, IsSVE (enlarged p) β v → BothUnstable p β v) ∧ Variation.{w} p β := by
  obtain ⟨U,ho,hp,b,hb,h⟩ := Robust.uniform_escape_order.{0,0,w}
  refine ⟨U,ho,hp,b,hb,?_⟩
  intro k p hc β hβ
  obtain ⟨hu,hs,he,hv,_⟩ := h (core p) hc β hβ
  have heq := unique_sve p β hu
  refine ⟨heq, fun v hV => unstable p β v hV (hs _ ((sve_iff p β v).mp hV).1), ?_⟩
  intro Ω _ _ X P _ κ v₀ hX
  obtain ⟨v,hV,hunique⟩ := heq
  filter_upwards [observed_variation hX hv, observed_exclusion hX he v hV] with x hx hn
  exact ⟨hx,fun u hu => (hunique u hu).symm ▸ hn⟩

theorem variation_family (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (Labels (n - 3)) = n ∧
    ∃ V : Set (Parameters (fixed (n - 3))), IsOpen V ∧ V.Nonempty ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ p ∈ V,
        Deterministic (enlarged p) ∧ ∀ β ≥ b,
          (∃! v, IsSVE (enlarged p) β v) ∧
          (∀ v, IsSVE (enlarged p) β v → BothUnstable p β v) ∧ Variation.{w} p β := by
  obtain ⟨U, hU, hp, b, hb, hall⟩ := uniform_variation.{w}
  obtain ⟨ho, hne⟩ := open_family (n - 3) hU hp
  exact ⟨card_labels_sub n hn, _, ho, hne, b, hb, fun p h =>
    ⟨deterministic _, hall (n - 3) p h⟩⟩

/-- All global forward solutions of each field outside its equilibrium
stable set have a single nonconstant periodic orbit as omega-limit. -/
def PeriodicOutside {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
    (β : Sensitivity) : Prop :=
  ∀ V, IsSVE T β V →
    (∀ v, IsNormalizedTrajectoryOn T β v (Ici 0) → ¬Tendsto v atTop (𝓝 V) →
      PeriodicOrbit (IsNormalizedTrajectoryOn T β) (realTimeLimits v)) ∧
    (∀ z, IsJointTrajectoryOn T β z (Ici 0) →
      ¬Tendsto z atTop (𝓝 (V, propensity T β V)) →
      IsNonconstantJointOrbit T β (realTimeLimits z))

def PeriodicSampling (p : Table k) (β : Sensitivity) : Prop :=
  ∀ {Ω : Type w} [MeasurableSpace Ω] [MeasurableSpace (Cell k)] {X : PhysicalDraws Ω k}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior (Labels k)} {v₀ : Valuation (Labels k)},
    ObjectiveSampling (A := Cell k) (Objective.canonical (enlarged p)) (Objective.rewards (enlarged p))
      X P β κ v₀ →
    ∀ᵐ x ∂P, IsNonconstantJointOrbit (enlarged p) β
      (subsequentialLimits (observedPair X κ v₀ x))

theorem periodic_outside_transfer {p : Table k} {β : Sensitivity}
    (h : PeriodicOutside (core p).tree β) : PeriodicOutside (enlarged p) β := by
  intro V hV
  obtain ⟨hn,hj⟩ := h _ ((sve_iff p β V).mp hV).1
  exact ⟨fun _ hv => normalized_periodic_transfer hV hn hv,
    fun _ hz => joint_periodic_transfer hV hj hz⟩

/-- It suffices to classify the three-class limit sets. This implication
does not supply the missing classification. -/
theorem periodic_family_transfer
    (h : ∃ U : Set Robust.Θ, IsOpen U ∧ Robust.plus ∈ U ∧ ∃ c : Sensitivity,
      ∀ θ ∈ U, ∀ β ≥ c,
        PeriodicOutside θ.tree β ∧ Robust.SelectedOrbit.{0,0,w} θ β)
    (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (Labels (n - 3)) = n ∧
    ∃ V : Set (Parameters (fixed (n - 3))), IsOpen V ∧ V.Nonempty ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ p ∈ V,
        Deterministic (enlarged p) ∧ ∀ β ≥ b,
          (∃! v, IsSVE (enlarged p) β v) ∧
          (∀ v, IsSVE (enlarged p) β v → BothUnstable p β v) ∧
          PeriodicOutside (enlarged p) β ∧ PeriodicSampling.{w} p β ∧ Variation.{w} p β := by
  obtain ⟨U,hU,hp,b,hb,hall⟩ := uniform_variation.{w}
  obtain ⟨W,hW,hw,c,hwc⟩ := h
  obtain ⟨ho,hne⟩ := open_family (n - 3) (hU.inter hW) ⟨hp,hw⟩
  refine ⟨card_labels_sub n hn, _,ho,hne,max b c, hb.trans_le (le_max_left _ _), ?_⟩
  intro p hV
  refine ⟨deterministic _,?_⟩
  intro β hβ
  obtain ⟨hu,hi,hv⟩ := hall _ p hV.1 β (le_trans (le_max_left _ _) hβ)
  obtain ⟨hd,hs⟩ := hwc _ hV.2 β (le_trans (le_max_right _ _) hβ)
  refine ⟨hu,hi,periodic_outside_transfer hd,?_,hv⟩
  intro Ω _ _ X P _ κ v₀ hX
  exact observed_periodic_transfer hX hs

end CQL.Embedding
