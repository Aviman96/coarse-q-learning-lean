module

public import CQL.MenuRewards.Design

/-!
# Induced menu mass, representative laws and active labels
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.MenuRewards.Data
open Probability

variable {A S : Type*} [DecidableEq A] [Fintype A] (D : Data A S)

theorem weight_lift (p : PhysicalMenu A) : D.weight (liftMenu p) = D.mass p := by
  simp [weight,lift_injective.eq_iff]

theorem supported {q : PhysicalMenu (Arm A)} (h : D.weight q ≠ 0) :
    ∃ p, liftMenu p = q := by
  by_contra! hne
  exact h (Finset.sum_eq_zero fun p _ => ite_eq_right (hne p))

theorem sum_lift {E : Type*} [AddCommMonoid E] (f : PhysicalMenu (Arm A) → E)
    (h : ∀ q, D.weight q = 0 → f q = 0) :
    ∑ q, f q = ∑ p, f (liftMenu p) := by
  rw [← Finset.sum_image (f := f) (s := Finset.univ) lift_injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hn
  apply h
  by_contra hq
  obtain ⟨p,hp⟩ := D.supported hq
  exact hn (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩)

variable [DecidableEq S]

theorem menu_eq (p : PhysicalMenu A) :
    (liftMenu p).val.image D.model.classOf = p.val.image D.label :=
  lift_label D.label p

theorem row_eq (p : PhysicalMenu A) (s : S) :
    representatives D.model.classOf (liftMenu p) s =
      (representatives D.label p s).image (Prod.mk p) :=
  lift_representatives D.label p s

theorem sum_row {E : Type*} [AddCommMonoid E] (p : PhysicalMenu A) (s : S) (f : Arm A → E) :
    ∑ i ∈ representatives D.model.classOf (liftMenu p) s, f i =
      ∑ a ∈ representatives D.label p s, f (p,a) := by
  rw [D.row_eq, Finset.sum_image]
  exact fun _ _ _ _ h => congrArg Prod.snd h

theorem size (p : PhysicalMenu A) (s : S) :
    (representatives D.model.classOf (liftMenu p) s).card =
      (representatives D.label p s).card := by
  rw [D.row_eq,Finset.card_image_of_injective]
  exact fun _ _ h => congrArg Prod.snd h

theorem uniform (p : PhysicalMenu A) (s : S) {a : A} (h : a ∈ representatives D.label p s) :
    D.model.implementation.weight (liftMenu p) s (p,a) =
      1 / ((representatives D.label p s).card : ℝ) := by
  have ha : (p,a) ∈ representatives D.model.classOf (liftMenu p) s := by
    rw [D.row_eq]
    exact Finset.mem_image_of_mem _ h
  change (uniformKernel D.model.classOf).weight _ _ _ = _
  rw [uniformKernel_weight,ite_eq_left ha,D.size]

def average (p : PhysicalMenu A) (s : S) :=
  (∑ a ∈ representatives D.label p s, D.mean p a) / ((representatives D.label p s).card : ℝ)

theorem representative_mean (p : PhysicalMenu A) (s : S) :
    physicalMean D.model.implementation D.model.mean (liftMenu p) s = D.average p s := by
  change physicalMean (uniformKernel D.model.classOf) _ _ _ = _
  rw [physicalMean_uniform,D.sum_row,D.size,average]
  refine congrArg (· / _) (Finset.sum_congr rfl fun a ha => ?_)
  change (∫ r : ℝ, r ∂D.rewards.law (p,a)) = _
  rw [D.rewards_eq p (Finset.mem_filter.mp ha).1]
  rfl

variable [Fintype S]

theorem active (s : S) :
    s ∈ D.model.activeLabels ↔ ∃ p, 0 < D.mass p ∧ s ∈ p.val.image D.label := by
  rw [D.model.mem_activeLabels]
  constructor
  · rintro ⟨q,hq,hs⟩
    obtain ⟨p,rfl⟩ := D.supported hq.ne'
    exact ⟨p,(D.weight_lift p) ▸ (show 0 < D.weight (liftMenu p) from hq),D.menu_eq p ▸ hs⟩
  · rintro ⟨p,hp,hs⟩
    refine ⟨liftMenu p,?_,by rwa [D.menu_eq]⟩
    exact hp.trans_eq (D.weight_lift p).symm

end CQL.MenuRewards.Data
