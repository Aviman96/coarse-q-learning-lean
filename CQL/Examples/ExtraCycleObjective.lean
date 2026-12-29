module

public import CQL.Examples.ExtraCycleTree
public import CQL.Dynamics.TreeRelabel
public import CQL.Examples.CycleAttainmentSampling

/-!
# Deterministic arms for the additional cyclic examples

December 24, lines 5878–5893, physical p. 104. One physical alternative per
supported incidence implements either specification, even when two rewards
in a class coincide. The fixed implementation may use any supported kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.ExtraCycle.Objective
open Probability Cycling.Robust.Attainment.Sampling

variable (T : ReducedTree (Fin 3))

abbrev Arms := Incidence T.support

def label (i : Arms T) : Fin 3 := i.2.val

/-- Only the alternatives assigned to this row occur in its physical menu. -/
def row (ω : Menu T.support) : PhysicalMenu (Arms T) :=
  ⟨Finset.univ.filter fun i => i.1 = ω, by
    obtain ⟨s,hs⟩ := T.support.menu_ne ω.val ω.property
    exact ⟨⟨ω,⟨s,hs⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩

theorem mem_row (ω : Menu T.support) (i : Arms T) : i ∈ (row T ω).val ↔ i.1 = ω := by
  simp [row]

theorem row_image (ω : Menu T.support) : (row T ω).val.image (label T) = ω.val := by
  ext s
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨ν,i⟩,h,rfl⟩
    have e : ν = ω := (mem_row T ω _).mp h
    subst ν
    exact i.property
  · exact fun hs => ⟨⟨ω,⟨s,hs⟩⟩,(mem_row T ω _).mpr rfl,rfl⟩

/-- Distinct incidences are distinct alternatives. Every available class has
exactly its assigned alternative, regardless of the within-class kernel. -/
theorem one_representative (ω : Menu T.support) (s : Fin 3) (hs : s ∈ ω.val) :
    representatives (label T) (row T ω) s = {⟨ω,⟨s,hs⟩⟩} := by
  ext i
  rw [representatives, Finset.mem_filter, mem_row, Finset.mem_singleton]
  constructor
  · rcases i with ⟨ν,⟨u,hu⟩⟩
    change ν = ω ∧ u = s → _
    rintro ⟨rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨rfl,rfl⟩

def mass (ψ : PhysicalMenu (Arms T)) : ℝ :=
  ∑ ω : Menu T.support, if ψ = row T ω then T.parameters.mass ω else 0

theorem mass_nonneg (ψ : PhysicalMenu (Arms T)) : 0 ≤ mass T ψ :=
  Finset.sum_nonneg fun ω _ => ite_nonneg (T.parameters.mass_pos ω).le le_rfl

theorem mass_pos (ψ : PhysicalMenu (Arms T)) :
    0 < mass T ψ ↔ ∃ ω : Menu T.support, ψ = row T ω := by
  rw [mass, Finset.sum_pos_iff_of_nonneg (fun ω _ =>
    ite_nonneg (T.parameters.mass_pos ω).le le_rfl)]
  have h (ω : Menu T.support) :
      0 < (if ψ = row T ω then T.parameters.mass ω else 0) ↔ ψ = row T ω := by
    by_cases he : ψ = row T ω <;> simp [he, T.parameters.mass_pos]
  simp [h]

variable (K : WithinClassKernel (label T))

def problem : ObjectiveModel (Arms T) (Fin 3) where
  classOf := label T
  mass := mass T
  mass_nonneg := mass_nonneg T
  sum_mass := by
    unfold mass
    rw [Finset.sum_comm]
    simpa using T.parameters.sum_mass
  implementation := K
  mean := T.parameters.payoff

theorem active (s : Fin 3) : s ∈ (problem T K).activeLabels := by
  obtain ⟨ω,hω,hs⟩ := T.support.covers s
  let m : Menu T.support := ⟨ω,hω⟩
  rw [ObjectiveModel.mem_activeLabels]
  refine ⟨row T m, (mass_pos T _).mpr ⟨m,rfl⟩, ?_⟩
  change s ∈ (row T m).val.image (label T)
  rwa [row_image]

def labels : (problem T K).ActiveClass ≃ Fin 3 where
  toFun := Subtype.val
  invFun s := ⟨s,active T K s⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem row_mean (ω : Menu T.support) (s : Fin 3) :
    physicalMean K T.parameters.payoff (row T ω) s = payoff0 T ω.val s := by
  by_cases hs : s ∈ ω.val
  · have hk := K.sum_one (row T ω) s (by rwa [row_image])
    rw [one_representative T ω s hs, Finset.sum_singleton] at hk
    rw [physicalMean, one_representative T ω s hs, Finset.sum_singleton, hk, one_mul,
      payoff0_of_mem T ω.property hs]
  · have h : ¬(representatives (label T) (row T ω) s).Nonempty := by
      rwa [representatives_nonempty_iff, row_image]
    rw [physicalMean, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty,
      payoff0_of_notMem T ω.val hs]

theorem class_mass (ν : Finset (Fin 3)) :
    (∑ ψ : PhysicalMenu (Arms T) with ψ.val.image (label T) = ν, mass T ψ) = mass0 T ν := by
  unfold mass
  rw [Finset.sum_comm]
  have term (ω : Menu T.support) :
      (∑ ψ : PhysicalMenu (Arms T) with ψ.val.image (label T) = ν,
        if ψ = row T ω then T.parameters.mass ω else 0) =
      if ω.val = ν then T.parameters.mass ω else 0 := by
    simp [Finset.sum_ite_eq', row_image]
  simp_rw [term]
  by_cases h : ν ∈ T.support.menus
  · rw [mass0_of_mem T h]
    let m : Menu T.support := ⟨ν,h⟩
    have hm (ω : Menu T.support) : ω.val = ν ↔ ω = m := by
      exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp [hm, m]
  · rw [mass0_of_notMem T h]
    apply Finset.sum_eq_zero
    intro ω _
    exact ite_eq_right (fun e : ω.val = ν => h (e ▸ ω.property))

/-- The canonical objective reduction recovers every mass and every incidence
payoff, using the original names for the three active classes. -/
theorem reduction : TableRelabel (problem T K).reducedTree T (labels T K) := by
  let D := problem T K
  have orig (ω : Finset D.ActiveClass) : ω.image (labels T K) = D.originalMenu ω := by
    rw [ObjectiveModel.originalMenu, Finset.map_eq_image]
    rfl
  constructor
  · intro ω
    rw [orig, ObjectiveModel.reduced_mass0_original]
    exact class_mass T _
  intro ω s hs
  rw [orig, ObjectiveModel.reduced_incidence_mean D ω.property hs]
  apply (div_eq_iff ((D.mem_reducedSupport ω.val).mp ω.property).ne').mpr
  rw [mul_comm, D.fiberMass_eq_original, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ψ hψ
  rcases (D.mass_nonneg ψ).eq_or_lt with hz | hp
  · change D.mass ψ * _ = D.mass ψ * _
    rw [← hz, zero_mul, zero_mul]
  obtain ⟨m,rfl⟩ := (mass_pos T ψ).mp hp
  have he : (row T m).val.image (label T) = D.originalMenu ω.val := (Finset.mem_filter.mp hψ).2
  rw [row_image] at he
  change D.mass (row T m) * physicalMean K T.parameters.payoff (row T m) s.val =
    D.mass (row T m) * payoff0 T (D.originalMenu ω.val) s.val
  rw [row_mean, he]

def rewards : RewardLaws (Arms T) where
  law i := Measure.dirac (T.parameters.payoff i)
  probability _ := inferInstance

theorem moments : RewardMoments (problem T K) (rewards T) (∑ i, T.parameters.payoff i ^ 2) := by
  refine ⟨fun _ => integrable_dirac (by simp), fun i => ?_, fun i => ?_⟩
  · simp only [rewards, integral_dirac]
    exact Finset.single_le_sum (f := fun j => T.parameters.payoff j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · simp [problem, rewards]

/-- No further sampling hypothesis. The same arm laws and menu mass work at every
finite sensitivity and for all initial valuations and positive priors. -/
theorem sampling (β : Sensitivity) (κ : Prior (Fin 3)) (v₀ : Valuation (Fin 3)) :
    letI : MeasurableSpace (Arms T) := ⊤
    ∃ X : Draws (Space (Arms T)) (Arms T) (Fin 3),
      ObjectiveSampling (problem T K) (rewards T) X (law (Arms T)) β κ v₀ := by
  let : MeasurableSpace (Arms T) := ⊤
  let : MeasurableSingletonClass (Arms T) := ⟨fun _ => trivial⟩
  obtain ⟨ω,hω,hs⟩ := T.support.covers 0
  let : Nonempty (Arms T) := ⟨⟨⟨ω,hω⟩,⟨0,hs⟩⟩⟩
  exact exists_sampling (problem T K) (rewards T) β κ v₀

end CQL.ExtraCycle.Objective
