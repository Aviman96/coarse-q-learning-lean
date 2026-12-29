module

public import CQL.Core.ObjectiveMenu

/-!
# Reduction to supported incidences

Appendix A, lines 108–115 and 125–150 (PDF p. 48). Every nonempty physical
menu has a mass, possibly zero. The reduced class type retains precisely the
labels that occur in a positive-mass physical menu.
-/

@[expose] public section

noncomputable section

namespace CQL.ObjectiveModel

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S)

/-- The labels of positive availability. -/
def activeLabels : Finset S :=
  Finset.univ.filter fun s => ∃ ψ, 0 < D.mass ψ ∧ s ∈ ψ.val.image D.classOf

abbrev ActiveClass := ↥D.activeLabels

@[simp] theorem mem_activeLabels (s : S) :
    s ∈ D.activeLabels ↔ ∃ ψ, 0 < D.mass ψ ∧ s ∈ ψ.val.image D.classOf := by
  simp [activeLabels]

theorem mem_activeLabels_iff_pos_availability (s : S) :
    s ∈ D.activeLabels ↔ 0 < ∑ ψ : PhysicalMenu A with s ∈ ψ.val.image D.classOf, D.mass ψ := by
  rw [mem_activeLabels, Finset.sum_pos_iff_of_nonneg fun ψ _ => D.mass_nonneg ψ]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-- Class menu in active coordinates. On positive-mass menus it contains every
original label, as shown by `originalMenu_classMenu`. -/
def classMenu (ψ : PhysicalMenu A) : Finset D.ActiveClass :=
  (ψ.val.image D.classOf).subtype (· ∈ D.activeLabels)

@[simp] theorem mem_classMenu (ψ : PhysicalMenu A) (s : D.ActiveClass) :
    s ∈ D.classMenu ψ ↔ s.val ∈ ψ.val.image D.classOf := Finset.mem_subtype

/-- View an active class menu in the original label set. -/
def originalMenu (ω : Finset D.ActiveClass) : Finset S :=
  ω.map (Function.Embedding.subtype _)

theorem originalMenu_classMenu {ψ : PhysicalMenu A} (hψ : 0 < D.mass ψ) :
    D.originalMenu (D.classMenu ψ) = ψ.val.image D.classOf :=
  Finset.subtype_map_of_mem fun s hs => (D.mem_activeLabels s).2 ⟨ψ, hψ, hs⟩

/-- All physical menus giving a particular active class menu. -/
def fiber (ω : Finset D.ActiveClass) : Finset (PhysicalMenu A) :=
  Finset.univ.filter fun ψ => D.classMenu ψ = ω

@[simp] theorem mem_fiber (ω : Finset D.ActiveClass) (ψ : PhysicalMenu A) :
    ψ ∈ D.fiber ω ↔ D.classMenu ψ = ω := by simp [fiber]

/-- Total probability of a class-menu fiber. -/
def fiberMass (ω : Finset D.ActiveClass) : ℝ := ∑ ψ ∈ D.fiber ω, D.mass ψ

theorem fiberMass_nonneg (ω : Finset D.ActiveClass) : 0 ≤ D.fiberMass ω :=
  Finset.sum_nonneg fun ψ _ => D.mass_nonneg ψ

theorem fiberMass_pos_iff (ω : Finset D.ActiveClass) :
    0 < D.fiberMass ω ↔ ∃ ψ, D.classMenu ψ = ω ∧ 0 < D.mass ψ := by
  rw [fiberMass, Finset.sum_pos_iff_of_nonneg fun ψ _ => D.mass_nonneg ψ]
  simp only [mem_fiber]

theorem sum_fibers (F : PhysicalMenu A → ℝ) :
    ∑ ω, ∑ ψ ∈ D.fiber ω, F ψ = ∑ ψ, F ψ :=
  Finset.sum_fiberwise Finset.univ D.classMenu F

theorem sum_fiberMass : ∑ ω, D.fiberMass ω = 1 :=
  (D.sum_fibers D.mass).trans D.sum_mass

/-- Fiber sums in active coordinates agree with the original physical fibers.
This also accounts for zero-mass menus containing inactive labels. -/
theorem sum_fiber_eq_original (ω : Finset D.ActiveClass) (F : PhysicalMenu A → ℝ) :
    ∑ ψ ∈ D.fiber ω, D.mass ψ * F ψ =
      ∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = D.originalMenu ω, D.mass ψ * F ψ := by
  rw [fiber, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rcases (D.mass_nonneg ψ).eq_or_lt with hz | hp
  · simp [← hz]
  · have h : D.classMenu ψ = ω ↔ ψ.val.image D.classOf = D.originalMenu ω := by
      rw [← D.originalMenu_classMenu hp]
      exact (Finset.map_injective (Function.Embedding.subtype _)).eq_iff.symm
    simp only [h]

theorem fiberMass_eq_original (ω : Finset D.ActiveClass) :
    D.fiberMass ω = ∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = D.originalMenu ω, D.mass ψ := by
  simpa only [mul_one, fiberMass] using D.sum_fiber_eq_original ω (fun _ => 1)

/-- Support of the pushforward menu distribution, on classes of positive availability. -/
def reducedSupport : MenuSupport D.ActiveClass where
  menus := Finset.univ.filter fun ω => 0 < D.fiberMass ω
  support_ne := by
    have h : 0 < ∑ ω, D.fiberMass ω := D.sum_fiberMass ▸ zero_lt_one
    obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg fun ω _ => D.fiberMass_nonneg ω).1 h
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩
  menu_ne ω hω := by
    obtain ⟨ψ, rfl, hp⟩ := (D.fiberMass_pos_iff ω).1 (Finset.mem_filter.mp hω).2
    obtain ⟨a, ha⟩ := ψ.property
    have hs := Finset.mem_image_of_mem D.classOf ha
    exact ⟨⟨D.classOf a, (D.mem_activeLabels _).2 ⟨ψ, hp, hs⟩⟩, (D.mem_classMenu _ _).2 hs⟩
  covers s := by
    obtain ⟨ψ, hp, hs⟩ := (D.mem_activeLabels s.val).1 s.property
    exact ⟨D.classMenu ψ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.fiberMass_pos_iff _).2 ⟨ψ, rfl, hp⟩⟩,
      (D.mem_classMenu _ _).2 hs⟩

@[simp] theorem mem_reducedSupport (ω : Finset D.ActiveClass) :
    ω ∈ D.reducedSupport.menus ↔ 0 < D.fiberMass ω := by simp [reducedSupport]

/-- A raw label menu has positive probability exactly when it is the image of
a supported menu on the active class type. -/
theorem original_mass_pos_iff (ω : Finset S) :
    0 < (∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = ω, D.mass ψ) ↔
      ∃ ν : Menu D.reducedSupport, D.originalMenu ν.val = ω := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hp⟩ := (Finset.sum_pos_iff_of_nonneg fun ψ _ => D.mass_nonneg ψ).1 h
    exact ⟨⟨D.classMenu ψ, (D.mem_reducedSupport _).2 ((D.fiberMass_pos_iff _).2 ⟨ψ, rfl, hp⟩)⟩,
      (D.originalMenu_classMenu hp).trans (Finset.mem_filter.mp hψ).2⟩
  · rintro ⟨ν, rfl⟩
    rw [← D.fiberMass_eq_original]
    exact (D.mem_reducedSupport _).1 ν.property

/-- Finite disintegration over the supported class menus. The right side
keeps every physical menu, including those outside the positive support. -/
theorem sum_supported_fibers (F : PhysicalMenu A → ℝ) (hz : ∀ ψ, D.mass ψ = 0 → F ψ = 0) :
    ∑ ω : Menu D.reducedSupport, ∑ ψ ∈ D.fiber ω.val, F ψ = ∑ ψ, F ψ := by
  rw [← Finset.sum_subtype D.reducedSupport.menus (fun _ => Iff.rfl)
    (fun ω => ∑ ψ ∈ D.fiber ω, F ψ), ← D.sum_fibers F]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ω _ hω
  apply Finset.sum_eq_zero
  intro ψ hψ
  apply hz
  have hn : ¬ 0 < D.mass ψ := fun hp => hω ((D.mem_reducedSupport _).2
    ((D.fiberMass_pos_iff _).2 ⟨ψ, (D.mem_fiber _ _).1 hψ, hp⟩))
  exact le_antisymm (le_of_not_gt hn) (D.mass_nonneg ψ)

/-- Reduced probabilities and conditional mean payoffs on supported incidences. -/
def reducedTree : ReducedTree D.ActiveClass where
  support := D.reducedSupport
  parameters := {
    mass := fun ω => D.fiberMass ω.val
    mass_pos := fun ω => (D.mem_reducedSupport _).1 ω.property
    sum_mass := (D.sum_supported_fibers D.mass (fun _ h => h)).trans D.sum_mass
    payoff := fun i =>
      (∑ ψ ∈ D.fiber i.1.val,
        D.mass ψ * physicalMean D.implementation D.mean ψ i.2.val.val) / D.fiberMass i.1.val }

/-- The zero-extended reduced probability agrees with the pushforward on every menu. -/
theorem reduced_mass0 (ω : Finset D.ActiveClass) :
    mass0 D.reducedTree ω = D.fiberMass ω := by
  by_cases h : ω ∈ D.reducedSupport.menus
  · exact mass0_of_mem D.reducedTree h
  · rw [mass0_of_notMem D.reducedTree h]
    exact (le_antisymm (le_of_not_gt (mt (D.mem_reducedSupport ω).2 h)) (D.fiberMass_nonneg ω)).symm

theorem reduced_mass0_original (ω : Finset D.ActiveClass) :
    mass0 D.reducedTree ω =
      ∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = D.originalMenu ω, D.mass ψ :=
  (D.reduced_mass0 ω).trans (D.fiberMass_eq_original ω)

/-- Conditional mean on each supported available pair, using the original objective menus. -/
theorem reduced_incidence_mean {ω : Finset D.ActiveClass} {s : D.ActiveClass}
    (hω : ω ∈ D.reducedSupport.menus) (hs : s ∈ ω) :
    payoff0 D.reducedTree ω s =
      (∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = D.originalMenu ω,
        D.mass ψ * physicalMean D.implementation D.mean ψ s.val) / D.fiberMass ω := by
  rw [payoff0_of_mem D.reducedTree hω hs]
  exact congrArg (· / D.fiberMass ω)
    (D.sum_fiber_eq_original ω (fun ψ => physicalMean D.implementation D.mean ψ s.val))

end CQL.ObjectiveModel
