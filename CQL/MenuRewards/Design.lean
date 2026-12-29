module

public import CQL.Core.Reduction
public import CQL.Probability.ObjectiveReward

/-!
# Reward laws indexed by physical menu

December 24, footnote 11. Only outcomes of available pairs are constrained.
A label (p,a) records the current menu for the implementation and reward
mechanisms. The learner continues to see the same classes.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.MenuRewards
open Probability

abbrev Arm (A : Type*) [DecidableEq A] := PhysicalMenu A × A

structure Data (A S : Type*) [Fintype A] [DecidableEq A] where
  label : A → S
  mass : PhysicalMenu A → ℝ
  nonneg : ∀ p, 0 ≤ mass p
  total : ∑ p, mass p = 1
  law : PhysicalMenu A → A → Measure ℝ
  probability : ∀ p a, a ∈ p.val → IsProbabilityMeasure (law p a)

variable {A S : Type*} [DecidableEq A]

def liftMenu (p : PhysicalMenu A) : PhysicalMenu (Arm A) :=
  ⟨p.val.image (Prod.mk p), p.property.image _⟩

theorem lift_label (ρ : A → S) [DecidableEq S] (p : PhysicalMenu A) :
    (liftMenu p).val.image (fun i => ρ i.2) = p.val.image ρ := by
  rw [liftMenu,Finset.image_image]
  rfl

theorem lift_representatives (ρ : A → S) [DecidableEq S] (p : PhysicalMenu A) (s : S) :
    representatives (fun i : Arm A => ρ i.2) (liftMenu p) s =
      (representatives ρ p s).image (Prod.mk p) := by
  rw [representatives,liftMenu,Finset.filter_image]
  rfl

theorem lift_injective : Function.Injective (liftMenu (A := A)) := by
  intro p q he
  have h := congrArg (fun r : PhysicalMenu (Arm A) => r.val.image Prod.snd) he
  exact Subtype.ext (by simpa [liftMenu,Finset.image_image] using h)

variable [Fintype A] (D : Data A S)

theorem Data.exists_supported : ∃ p, 0 < D.mass p := by
  have h : 0 < ∑ p, D.mass p := zero_lt_one.trans_eq D.total.symm
  obtain ⟨p,_,hp⟩ := (Finset.sum_pos_iff_of_nonneg fun p _ => D.nonneg p).mp h
  exact ⟨p,hp⟩

def Data.mean (p : PhysicalMenu A) (a : A) := ∫ r : ℝ, r ∂D.law p a

def Data.rewards : RewardLaws (Arm A) where
  law i := if i.2 ∈ i.1.val then D.law i.1 i.2 else Measure.dirac 0
  probability i := by
    split
    · exact D.probability _ _ ‹_›
    · infer_instance

theorem Data.rewards_eq (p : PhysicalMenu A) {a : A} (ha : a ∈ p.val) :
    D.rewards.law (p,a) = D.law p a := ite_eq_left ha

def Data.weight (q : PhysicalMenu (Arm A)) : ℝ :=
  ∑ p, if liftMenu p = q then D.mass p else 0

theorem Data.integrate (f : PhysicalMenu (Arm A) → ℝ) :
    ∑ q, D.weight q * f q = ∑ p, D.mass p * f (liftMenu p) := by
  simp only [Data.weight,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by simp [ite_mul]

variable [DecidableEq S]

def Data.model : ObjectiveModel (Arm A) S where
  classOf i := D.label i.2
  mass := D.weight
  mass_nonneg _ := Finset.sum_nonneg fun p _ => by split <;> first | exact D.nonneg p | exact le_rfl
  sum_mass := by simpa [D.total] using D.integrate (fun _ => 1)
  implementation := uniformKernel _
  mean i := ∫ r : ℝ, r ∂D.rewards.law i

theorem Data.moments {M₂ : ℝ}
    (hi : ∀ (p : PhysicalMenu A) a, a ∈ p.val → Integrable (fun r : ℝ => r^2) (D.law p a))
    (hm : ∀ (p : PhysicalMenu A) a, a ∈ p.val → (∫ r : ℝ, r^2 ∂D.law p a) ≤ M₂) :
    RewardMoments D.model D.rewards M₂ := by
  have hM : 0 ≤ M₂ := by
    obtain ⟨p,_⟩ := D.exists_supported
    obtain ⟨a,ha⟩ := p.property
    exact (integral_nonneg (μ := D.law p a) fun r : ℝ => sq_nonneg r).trans (hm p a ha)
  refine ⟨?_,?_,fun _ => rfl⟩
  · rintro ⟨p,a⟩
    by_cases h : a ∈ p.val
    · rw [D.rewards_eq p h]
      exact hi p a h
    · simp [Data.rewards,h]
      exact integrable_dirac (by simp)
  · rintro ⟨p,a⟩
    by_cases h : a ∈ p.val
    · rw [D.rewards_eq p h]
      exact hm p a h
    · simpa [Data.rewards,h] using hM

end CQL.MenuRewards
