module

public import CQL.ExpandingVariation.Expansion
import Mathlib.Tactic.Linarith

/-! # Comparison of projected variation at a fixed incidence -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Probability Avoidance MeasureTheory

variable {I : Type*} [DecidableEq I]

theorem affine (L : Pair I →ₗ[ℝ] ℝ) (i : I) (p : Pair I) (r : ℝ) :
    L (outcome i r - p) = L (outcome i 0 - p) + L (0,Pi.single i 1) * r := by
  have he : outcome i r = outcome i 0 + r • ((0,Pi.single i 1) : Pair I) := by
    apply Prod.ext <;> funext j <;> by_cases hj : j = i <;> simp [outcome,hj]
  rw [map_sub,he,map_add,map_smul,map_sub,smul_eq_mul,mul_comm r,add_sub_right_comm]

theorem square_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : MemLp g 2 μ) :
    (∫ r, g r ∂μ)^2 ≤ ∫ r, (g r)^2 ∂μ := by
  let c := ∫ r, g r ∂μ
  have hi := (hg.integrable one_le_two).const_mul (2*c)
  calc
    _ = ∫ r, 2*c*g r - c^2 ∂μ := by
      rw [integral_sub hi (integrable_const _),integral_const_mul,integral_const,
        probReal_univ,one_smul]
      change c^2 = 2*c*c - c^2
      ring
    _ ≤ _ := integral_mono (hi.sub (integrable_const _)) hg.integrable_sq
      (fun r => by nlinarith [sq_nonneg (g r - c)])

theorem affine_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Integrable (fun r : ℝ => r^2) μ) (L : Pair I →ₗ[ℝ] ℝ) (i : I) (p : Pair I) :
    let g := fun r => L (outcome i r - p)
    MemLp g 2 μ ∧ (∫ r, g r ∂μ) = L (outcome i (∫ r : ℝ, r ∂μ) - p) := by
  have hr : MemLp (fun r : ℝ => r) 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h
  let a := L (outcome i 0 - p)
  let b := L (0,Pi.single i 1)
  intro g
  have he : g = fun r => a+b*r := funext (affine L i p)
  rw [he,affine L i p (∫ r : ℝ, r ∂μ)]
  exact ⟨(memLp_const a).add (hr.const_mul b),by
    rw [integral_add (integrable_const a) ((hr.integrable one_le_two).const_mul b),
      integral_const,probReal_univ,one_smul,integral_const_mul]⟩

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    {D : ObjectiveModel A S} {R : RewardLaws A} {M₂ : ℝ}

def law (D : ObjectiveModel A S) (R : RewardLaws A)
    (j : Incidence D.reducedTree.support) : Measure ℝ :=
  mixture D R (D.originalMenu j.1.val) j.2.val.val

theorem mass (D : ObjectiveModel A S) (m : Menu D.reducedTree.support) :
    rawMenuMass D (D.originalMenu m.val) = D.reducedTree.parameters.mass m := by
  rw [rawMenuMass,← D.reduced_mass0_original,mass0_of_mem D.reducedTree m.property]

theorem probability (D : ObjectiveModel A S) (R : RewardLaws A)
    (j : Incidence D.reducedTree.support) : IsProbabilityMeasure (law D R j) :=
  mixture_probability D R (by rw [mass]; exact D.reducedTree.parameters.mass_pos j.1)
    (Finset.mem_map.mpr ⟨j.2.val,j.2.property,rfl⟩)

theorem conditional_moments (hm : RewardMoments D R M₂)
    (j : Incidence D.reducedTree.support) (L : Pair D.ActiveClass →ₗ[ℝ] ℝ)
    (p : Pair D.ActiveClass) :
    let g := fun r => L (outcome j.2.val r - p)
    MemLp g 2 (law D R j) ∧ (∫ r, g r ∂law D R j) = L (mean D.reducedTree j - p) ∧
    L (mean D.reducedTree j - p)^2 ≤ ∫ r, (g r)^2 ∂law D R j := by
  let := probability D R j
  have hi : Integrable (fun r : ℝ => r^2) (law D R j) :=
    integrable_mixture D R hm.squareIntegrable _ _
  obtain ⟨hg,he⟩ := affine_moments hi L j.2.val p
  have hs : (∫ r : ℝ, r ∂law D R j) = payoff0 D.reducedTree j.1.val j.2.val := by
    rw [payoff0_of_mem D.reducedTree j.1.property j.2.property]
    exact mixture_incidence_mean D R hm j
  rw [hs] at he
  exact ⟨hg,he,he ▸ square_mean hg⟩

end CQL.ExpandingVariation
