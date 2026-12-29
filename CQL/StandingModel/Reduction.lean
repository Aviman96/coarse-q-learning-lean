module

public import CQL.StandingModel.Rows
public import CQL.Core.Reduction
import Mathlib.Tactic.NormNum

/-! # The entire reduced tree, evaluated on the original labels -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel.Figure

open MeasureTheory Probability

theorem supported (w : Finset Region) :
    (∃ m : Menu model.reducedSupport, model.originalMenu m.val = w) ↔
      w = mixed ∨ w = onlyC := by
  rw [← model.original_mass_pos_iff w]
  change 0 < rawMenuMass model w ↔ _
  rw [masses]
  by_cases hm : mixed = w
  · subst w
    norm_num
  by_cases hs : onlyC = w
  · subst w
    norm_num [hm]
  norm_num [hm,hs,Ne.symm hm,Ne.symm hs]

theorem reduced_mass (m : Menu model.reducedSupport) :
    (model.originalMenu m.val = mixed ∧ model.reducedTree.parameters.mass m = 4/10) ∨
    (model.originalMenu m.val = onlyC ∧ model.reducedTree.parameters.mass m = 6/10) := by
  have he : model.reducedTree.parameters.mass m =
      rawMenuMass model (model.originalMenu m.val) := model.fiberMass_eq_original _
  have hn : mixed ≠ onlyC := by decide
  rw [he,masses]
  rcases (supported _).mp ⟨m,rfl⟩ with h | h
  · exact Or.inl ⟨h,by rw [h,ite_eq_left rfl]⟩
  · exact Or.inr ⟨h,by rw [h,ite_eq_right hn,ite_eq_left rfl]⟩

theorem reduced_payoff (i : Incidence model.reducedSupport) :
    let w := model.originalMenu i.1.val
    let s := i.2.val.val
    let u := model.reducedTree.parameters.payoff i
    (∫ r : ℝ, r ∂mixture model laws w s) = u ∧
    ((w = mixed ∧ s = 0 ∧ u = 5/2) ∨
      (w = mixed ∧ s = 1 ∧ u = 1/2) ∨
      (w = onlyC ∧ s = 1 ∧ u = 1)) := by
  intro w s u
  refine ⟨mixture_incidence_mean model laws moments i,?_⟩
  have he : u = rawMean model w s := (rawMean_eq_reducedPayoff model i).symm
  have hs : s ∈ w := Finset.mem_map.mpr ⟨i.2.val,i.2.property,rfl⟩
  rcases (supported w).mp ⟨i.1,rfl⟩ with h | h
  · rw [h] at he hs
    rcases Finset.mem_insert.mp hs with hx | hx
    · exact Or.inl ⟨h,hx,he.trans (hx.symm ▸ means.1)⟩
    have hc : s = 1 := Finset.mem_singleton.mp hx
    exact Or.inr (Or.inl ⟨h,hc,he.trans (hc.symm ▸ means.2.1)⟩)
  rw [h] at he hs
  have hc : s = 1 := Finset.mem_singleton.mp hs
  exact Or.inr (Or.inr ⟨h,hc,he.trans (hc.symm ▸ means.2.2)⟩)

end CQL.StandingModel.Figure
