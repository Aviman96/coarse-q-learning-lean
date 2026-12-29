module

public import CQL.Core.ObjectiveReduction
public import CQL.WitnessTree.Payments
import Mathlib.Tactic.Positivity

/-!
# One alternative per supported incidence

The construction applies to arbitrary finite reduced trees. Only the
original class label is used when aggregating a physical menu.
-/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree.Physical
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def label (a : Incidence H) : S := a.2.val

def pack (m : Menu H) : PhysicalMenu (Incidence H) :=
  ⟨Finset.univ.filter (fun a : Incidence H => a.1 = m), by
    obtain ⟨i,hi⟩ := H.menu_ne _ m.property
    exact ⟨⟨m,⟨i,hi⟩⟩,by simp⟩⟩

@[simp] theorem mem_pack (a : Incidence H) (m : Menu H) :
    a ∈ (pack m).val ↔ a.1 = m := by simp [pack]

theorem class_menu (m : Menu H) : (pack m).val.image label = m.val := by
  ext i
  constructor
  · intro h
    obtain ⟨⟨n,j⟩,hn,rfl⟩ := Finset.mem_image.mp h
    have he : n = m := (mem_pack _ _).mp hn
    subst n
    exact j.property
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨m,⟨i,hi⟩⟩,by simp,rfl⟩

theorem pack_injective : Function.Injective (pack (H := H)) := by
  intro m n e
  apply Subtype.ext
  rw [← class_menu,← class_menu n,e]

theorem row (m : Menu H) (i : S) (hi : i ∈ m.val) :
    representatives label (pack m) i = {⟨m,⟨i,hi⟩⟩} := by
  ext a
  obtain ⟨n,⟨j,hj⟩⟩ := a
  rw [representatives,Finset.mem_filter,mem_pack,Finset.mem_singleton]
  constructor
  · rintro ⟨hn,hji⟩
    change n = m at hn
    change j = i at hji
    subst n j
    rfl
  · intro he
    exact ⟨congrArg Sigma.fst he,congrArg label he⟩

def law (p : Parameters H) (ψ : PhysicalMenu (Incidence H)) : ℝ :=
  ∑ m : Menu H, if pack m = ψ then p.mass m else 0

def implementation (p : Parameters H) : ObjectiveModel (Incidence H) S where
  classOf := label
  mass := law p
  mass_nonneg := by
    intro ψ
    apply Finset.sum_nonneg
    intro m _
    split
    · exact (p.mass_pos m).le
    · exact le_rfl
  sum_mass := by
    unfold law
    rw [Finset.sum_comm]
    simpa using p.sum_mass
  implementation := uniformKernel label
  mean := p.payoff

theorem sole_menu (p : Parameters H) (a : Incidence H) (ψ : PhysicalMenu (Incidence H)) :
    0 < (implementation p).mass ψ ∧ a ∈ ψ.val ↔ ψ = pack a.1 := by
  constructor
  · rintro ⟨h,h₁⟩
    by_contra he
    have hz : law p ψ = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      apply ite_eq_right
      intro hh
      subst ψ
      exact he (congrArg pack ((mem_pack _ _).mp h₁).symm)
    exact (ne_of_gt h) hz
  · rintro rfl
    refine ⟨?_,by simp⟩
    change 0 < law p (pack a.1)
    simpa [law,pack_injective.eq_iff] using p.mass_pos a.1

theorem weight (p : Parameters H) (m : Menu H) : law p (pack m) = p.mass m := by
  simp [law,pack_injective.eq_iff]

theorem mean (p : Parameters H) (m : Menu H) (i : S) (hi : i ∈ m.val) :
    physicalMean (implementation p).implementation (implementation p).mean (pack m) i =
      p.payoff ⟨m,⟨i,hi⟩⟩ := by
  change physicalMean (uniformKernel label) p.payoff _ _ = _
  rw [physicalMean_uniform,row m i hi]
  simp

end CQL.WitnessTree.Physical
