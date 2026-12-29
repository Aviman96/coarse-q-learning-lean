module

public import CQL.Examples.CyclingObjective
public import CQL.Examples.RobustTree
public import CQL.Dynamics.TreeRelabel
public import CQL.Probability.CyclingBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The five alternatives of Figure 4

December 24, lines 951–1017, 1046, 4102–4109 and 5356–5435.
The physical rows are fixed. Their three masses and the five means can
vary throughout the parameter space of E.2. At the specified positive
perturbation, deterministic arm rewards satisfy the moment conditions.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CQL.Cycling.Robust.Attainment
open Objective Probability

variable (θ : Θ) (K : WithinClassKernel Objective.classOf)

/-- The order is A₁, B₁, B₂, C₂, C₃. -/
def means : Alternatives → ℝ := ![θ.u, θ.v, θ.w, θ.z, θ.t]

def masses (p : PhysicalMenu Alternatives) : ℝ :=
  (if p = physicalAB then θ.a else 0) + (if p = physicalBC then θ.b else 0) +
  (if p = physicalC then θ.c else 0)

def problem : ObjectiveModel Alternatives Classes where
  classOf := Objective.classOf
  mass := masses θ
  mass_nonneg p := by
    have ha := θ.a_pos.le
    have hb := θ.b_pos.le
    have hc := θ.c_pos.le
    unfold masses
    exact add_nonneg (add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg hb le_rfl))
      (ite_nonneg hc le_rfl)
  sum_mass := by simpa [masses, Finset.sum_add_distrib] using θ.mass
  implementation := K
  mean := means θ

theorem plus_problem :
    (problem plus K).mass = physicalMass ∧
    (problem plus K).mean = ![1/100, 1, -1, 3/2, -3/4] := ⟨rfl,rfl⟩

theorem positive_rows (p : PhysicalMenu Alternatives) :
    0 < (problem θ K).mass p ↔ p = physicalAB ∨ p = physicalBC ∨ p = physicalC := by
  have h₁ : physicalAB ≠ physicalBC := by decide
  have h₂ : physicalAB ≠ physicalC := by decide
  have h₃ : physicalBC ≠ physicalC := by decide
  change 0 < masses θ p ↔ _
  constructor
  · intro hp
    by_contra! h
    simp [masses,h.1,h.2.1,h.2.2] at hp
  · rintro (rfl | rfl | rfl) <;>
      simp [masses,h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm,θ.a_pos,θ.b_pos,θ.c_pos]

theorem active (s : Classes) : s ∈ (problem θ K).activeLabels := by
  rw [ObjectiveModel.mem_activeLabels]
  fin_cases s
  · exact ⟨physicalAB,(positive_rows θ K _).mpr (.inl rfl),
      by change 0 ∈ physicalAB.val.image Objective.classOf; decide⟩
  · exact ⟨physicalAB,(positive_rows θ K _).mpr (.inl rfl),
      by change 1 ∈ physicalAB.val.image Objective.classOf; decide⟩
  · exact ⟨physicalC,(positive_rows θ K _).mpr (.inr (.inr rfl)),
      by change 2 ∈ physicalC.val.image Objective.classOf; decide⟩

def labels : (problem θ K).ActiveClass ≃ Classes where
  toFun := Subtype.val
  invFun s := ⟨s,active θ K s⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mean_single {p : PhysicalMenu Alternatives} {s : Classes} {i : Alternatives}
    (hi : representatives Objective.classOf p s = {i}) :
    physicalMean K (means θ) p s = means θ i := by
  have ha := (representatives_nonempty_iff Objective.classOf p s).mp
    (hi ▸ Finset.singleton_nonempty i)
  have hk := K.sum_one p s ha
  rw [hi, Finset.sum_singleton] at hk
  simp [physicalMean,hi,hk]

/-- Off the menu both sides are zero. On it, every implementation
kernel selects the sole representative of each available class. -/
theorem row_means (p : PhysicalMenu Alternatives) (hp : 0 < (problem θ K).mass p) :
    physicalMean K (means θ) p = payoff0 θ.tree (p.val.image Objective.classOf) := by
  obtain ⟨hab,hbc,hc⟩ := class_images
  obtain ⟨mAB,mBC,mC⟩ := θ.payoff_table
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := representatives_table
  rcases (positive_rows θ K p).mp hp with rfl | rfl | rfl
  · rw [hab,mAB]
    funext s
    fin_cases s
    · exact mean_single θ K a₀
    · exact mean_single θ K a₁
    · simp [physicalMean, show representatives Objective.classOf physicalAB 2 = ∅ by decide]
  · rw [hbc,mBC]
    funext s
    fin_cases s
    · simp [physicalMean, show representatives Objective.classOf physicalBC 0 = ∅ by decide]
    · exact mean_single θ K a₂
    · exact mean_single θ K a₃
  · rw [hc,mC]
    funext s
    fin_cases s
    · simp [physicalMean, show representatives Objective.classOf physicalC 0 = ∅ by decide]
    · simp [physicalMean, show representatives Objective.classOf physicalC 1 = ∅ by decide]
    · exact mean_single θ K a₄

private theorem mass_table (ν : Finset Classes) :
    (∑ p : PhysicalMenu Alternatives with p.val.image Objective.classOf = ν, masses θ p) =
      mass0 θ.tree ν := by
  rw [Finset.sum_filter]
  have row : ∀ p, (if p.val.image Objective.classOf = ν then masses θ p else 0) =
      masses θ p * (if p.val.image Objective.classOf = ν then (1:ℝ) else 0) := by
    intro p
    split <;> simp
  simp_rw [row]
  have small (f : PhysicalMenu Alternatives → ℝ) :
      ∑ p, masses θ p * f p =
        θ.a * f physicalAB + θ.b * f physicalBC + θ.c * f physicalC := by
    simp [masses,add_mul,ite_mul,Finset.sum_add_distrib]
  rw [small,class_images.1,class_images.2.1,class_images.2.2]
  have h₁ : ab ≠ bc := by decide
  have h₂ : ab ≠ onlyC := by decide
  have h₃ : bc ≠ onlyC := by decide
  by_cases ha : ab = ν
  · subst ν
    rw [mass0_of_mem θ.tree (show ab ∈ θ.tree.support.menus by change ab ∈ support.menus; decide)]
    change _ = θ.a
    simp only [h₁.symm,h₂.symm,↓reduceIte,mul_one,mul_zero,add_zero]
  by_cases hb : bc = ν
  · subst ν
    rw [mass0_of_mem θ.tree (show bc ∈ θ.tree.support.menus by change bc ∈ support.menus; decide)]
    change _ = θ.b
    simp only [h₁,h₃.symm,↓reduceIte,mul_one,mul_zero,zero_add,add_zero]
  by_cases hc : onlyC = ν
  · subst ν
    rw [mass0_of_mem θ.tree (show onlyC ∈ θ.tree.support.menus by change onlyC ∈ support.menus; decide)]
    change _ = θ.c
    simp only [h₂,h₃,↓reduceIte,mul_one,mul_zero,zero_add]
  have hm : ν ∉ support.menus := by simp [support, Ne.symm ha, Ne.symm hb, Ne.symm hc]
  simp [mass0_of_notMem θ.tree hm,ha,hb,hc]

/-- The canonical reduction recovers every mass and supported payoff. -/
theorem reduction : TableRelabel (problem θ K).reducedTree θ.tree (labels θ K) := by
  let D := problem θ K
  have hor (ω : Finset D.ActiveClass) : ω.image (labels θ K) = D.originalMenu ω := by
    rw [ObjectiveModel.originalMenu, Finset.map_eq_image]
    rfl
  constructor
  · intro ω
    rw [hor, ObjectiveModel.reduced_mass0_original]
    exact mass_table θ _
  intro ω i hi
  rw [hor, ObjectiveModel.reduced_incidence_mean D ω.property hi]
  apply (div_eq_iff ((D.mem_reducedSupport ω.val).mp ω.property).ne').mpr
  rw [mul_comm, D.fiberMass_eq_original, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hn : D.mass p = 0
  · change D.mass p * _ = D.mass p * _
    rw [hn,zero_mul,zero_mul]
  have hpos := lt_of_le_of_ne (D.mass_nonneg p) (Ne.symm hn)
  have he : p.val.image Objective.classOf = D.originalMenu ω.val := (Finset.mem_filter.mp hp).2
  change D.mass p * physicalMean K (means θ) p i.val =
    D.mass p * payoff0 θ.tree (D.originalMenu ω.val) i.val
  rw [row_means θ K p hpos,he]

/-- Equality in each of the three necessary bounds on the same model. -/
theorem counts :
    let D := problem θ K
    Fintype.card D.ActiveClass = 3 ∧ D.availableAlternatives.card = 5 ∧
      D.reducedTree.support.menus.card = 3 := by
  intro D
  refine ⟨(Fintype.card_congr (labels θ K)).trans (Fintype.card_fin 3),?_,?_⟩
  · have all : D.availableAlternatives = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rw [ObjectiveModel.mem_availableAlternatives]
      have hp := positive_rows θ K
      fin_cases i
      · exact ⟨physicalAB,(hp _).mpr (.inl rfl),by decide⟩
      · exact ⟨physicalAB,(hp _).mpr (.inl rfl),by decide⟩
      · exact ⟨physicalBC,(hp _).mpr (.inr (.inl rfl)),by decide⟩
      · exact ⟨physicalBC,(hp _).mpr (.inr (.inl rfl)),by decide⟩
      · exact ⟨physicalC,(hp _).mpr (.inr (.inr rfl)),by decide⟩
    rw [all,Finset.card_univ,Fintype.card_fin]
  · let e := (labels θ K).finsetCongr
    have he : D.reducedTree.support.menus.map e.toEmbedding = θ.tree.support.menus := by
      ext w
      obtain ⟨ν,rfl⟩ := e.surjective w
      rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,← mass0_pos_iff,← mass0_pos_iff,
        (reduction θ K).1]
      simp [e,Equiv.finsetCongr_apply,Finset.map_eq_image]
    rw [← Finset.card_map (f := e.toEmbedding),he]
    change support.menus.card = 3
    decide

/-- A concrete choice of reward laws for the positive perturbation. -/
def laws : RewardLaws Alternatives where
  law a := Measure.dirac (means plus a)
  probability _ := inferInstance

theorem moments : RewardMoments (problem plus K) laws (9/4) := by
  refine ⟨fun _ => integrable_dirac (by simp),fun a => ?_,fun _ => integral_dirac _ _⟩
  change (∫ r : ℝ, r^2 ∂Measure.dirac (means plus a)) ≤ 9/4
  rw [integral_dirac]
  change (![1/100, 1, -1, 3/2, -3/4] a : ℝ)^2 ≤ 9/4
  fin_cases a <;> norm_num

end CQL.Cycling.Robust.Attainment
