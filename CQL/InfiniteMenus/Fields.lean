module

public import CQL.InfiniteMenus.Moments
public import CQL.InfiniteMenus.Transition
public import CQL.MenuRewards.Application

/-!
# Reduction of the physical selection and reward rates

Only positively available labels enter the reduced tree. The reward
contribution and the mean fields are computed from the state law and
the two original kernels.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace CQL.InfiniteMenus.Data
open Probability

variable {Z A S : Type*} [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S]
  [Fintype S] (D : Data Z A S)

theorem active (s : S) :
    s ∈ D.finite.model.activeLabels ↔ ∃ p : PhysicalMenu S, 0 < D.mass p ∧ s ∈ p.val := by
  simpa only [finite,Finset.image_id] using D.finite.active s

theorem finite_mass (p : PhysicalMenu S) : D.finite.probabilityOf p.val = D.mass p := by
  simp [MenuRewards.Data.probabilityOf,finite,Finset.sum_filter,← Subtype.ext_iff]

theorem finite_mix {p : PhysicalMenu S} {s : S} (hp : 0 < D.mass p) (hs : s ∈ p.val) :
    mixture D.finite.model D.finite.rewards p.val s = D.mix p s := by
  rw [D.finite.original_mixture,D.finite_mass]
  simp [finite,Finset.sum_filter,← Subtype.ext_iff,div_self hp.ne',representatives_id p hs,
    law,hp,hs]

/-- Recover the menu in the original label set for a supported active menu. -/
def original (w : Menu D.finite.model.reducedSupport) : PhysicalMenu S :=
  ⟨D.finite.model.originalMenu w.val,
    (D.finite.model.reducedSupport.menu_ne _ w.property).map⟩

theorem mass_reduction (w : Menu D.finite.model.reducedSupport) :
    D.finite.model.reducedTree.parameters.mass w = D.mass (D.original w) :=
  (mass0_of_mem D.finite.model.reducedTree w.property).symm.trans <|
    (D.finite.mass_reduction w.val).trans (D.finite_mass (D.original w))

variable {M₂ : ℝ} (h : D.Moments M₂)

include h in
theorem mean_reduction (i : Incidence D.finite.model.reducedSupport) :
    D.finite.model.reducedTree.parameters.payoff i = D.payoff (D.original i.1) i.2.val.val := by
  have hp := (D.finite.model.reducedTree.parameters.mass_pos i.1).trans_eq (D.mass_reduction i.1)
  have hs : i.2.val.val ∈ (D.original i.1).val := Finset.mem_map.mpr ⟨i.2.val,i.2.property,rfl⟩
  have hm := D.finite.moments (M₂ := M₂)
    (fun p s _ => (h.finite p s).1) (fun p s _ => (h.finite p s).2)
  exact (mixture_incidence_mean _ _ hm i).symm.trans
    ((congrArg (fun ν : Measure ℝ => ∫ r, r ∂ν) (D.finite_mix hp hs)).trans (h.mean hp hs))

private theorem integrate_cells (f : Z → ℝ) (g : PhysicalMenu S → Z → ℝ)
    (he : ∀ p, ∀ z ∈ D.cell p, f z = g p z)
    (hi : ∀ p, Integrable (g p) (D.state.restrict (D.cell p))) :
    ∫ z, f z ∂D.state = ∑ p, ∫ z in D.cell p, g p z ∂D.state := by
  have ht : ∑ p, D.state.restrict (D.cell p) = D.state := by
    ext B hB
    simp only [sum_apply,Measure.restrict_apply hB]
    exact (measure_partition D.state D.menu D.measurable B).symm
  have hae (p : PhysicalMenu S) : f =ᵐ[D.state.restrict (D.cell p)] g p :=
    (ae_restrict_mem (D.measurable_cell p)).mono (he p)
  calc
    _ = ∫ z, f z ∂∑ p, D.state.restrict (D.cell p) := by rw [ht]
    _ = _ := by
      rw [integral_finsetSum_measure (fun p _ => (hi p).congr (hae p).symm)]
      exact Finset.sum_congr rfl fun p _ => integral_congr_ae (hae p)

def chance (β : Sensitivity) (v : Valuation S) (s : S) :=
  ∫ z, logit β v (D.menu z).val s ∂D.state

def contribution (β : Sensitivity) (v : Valuation S) (s : S) :=
  ∫ z, logit β v (D.menu z).val s * D.average s z ∂D.state

def value (β : Sensitivity) (v : Valuation S) (s : S) :=
  D.contribution β v s / D.chance β v s

theorem finite_chance (β : Sensitivity) (v : Valuation S) :
    D.finite.chance β v = D.chance β v := by
  funext s
  rw [chance,D.integrate_cells _ (fun p _ => logit β v p.val s)
    (fun p z hz => by rw [show D.menu z = p from hz]) (fun _ => integrable_const _)]
  simp [MenuRewards.Data.chance,finite,integral_const,measureReal_def,mass]

include h in
theorem finite_contribution (β : Sensitivity) (v : Valuation S) :
    D.finite.contribution β v = D.contribution β v := by
  funext s
  have hi (p : PhysicalMenu S) :
      Integrable (fun z => logit β v p.val s * D.average s z) (D.state.restrict (D.cell p)) := by
    rcases (D.mass_nonneg p).eq_or_lt with hz | hp
    · rw [Measure.restrict_eq_zero.mpr ((D.mass_zero p).mp hz.symm)]
      simp
    by_cases hs : s ∈ p.val
    · exact (h.integrable hp hs).const_mul _
    · simp [hs]
  rw [contribution,D.integrate_cells _ _
    (fun p z hz => by rw [show D.menu z = p from hz]) hi,
    MenuRewards.Data.contribution,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [finite,Finset.image_id,integral_const_mul]
  rcases (D.mass_nonneg p).eq_or_lt with hz | hp
  · rw [Measure.restrict_eq_zero.mpr ((D.mass_zero p).mp hz.symm)]
    simp [← hz]
  by_cases hs : s ∈ p.val
  · rw [ite_eq_left hs]
    have he : D.finite.average p s = D.payoff p s := by
      simpa [MenuRewards.Data.average,finite,representatives_id p hs,
        MenuRewards.Data.mean,law,hp,hs] using h.mean hp hs
    change D.mass p * logit β v p.val s * D.finite.average p s = _
    rw [he,payoff]
    field_simp
  · simp [hs]

include h in
theorem finite_value (β : Sensitivity) (v : Valuation S) :
    D.finite.value β v = D.value β v := by
  funext s
  rw [MenuRewards.Data.value,D.finite_contribution h,D.finite_chance,value]

include h in
theorem rates (β : Sensitivity) (v : Valuation S) :
    let T := D.finite.model.reducedTree
    let V := D.finite.model.restrictValuation v
    propensity T β V = D.finite.model.restrictValuation (D.chance β v) ∧
    rewardMass T β V = D.finite.model.restrictValuation (D.contribution β v) ∧
    assessment T β V = D.finite.model.restrictValuation (D.value β v) := by
  simpa only [D.finite_chance,D.finite_contribution h,D.finite_value h] using D.finite.reduce β v

include h in
theorem fields (β : Sensitivity) (v : Valuation S) (x : PositiveSimplex D.finite.model.ActiveClass) :
    let T := D.finite.model.reducedTree
    let V := D.finite.model.restrictValuation v
    normalizedDrift T β V = D.finite.model.restrictValuation (D.value β v) - V ∧
    jointDrift T β (V,x.val) =
      (fun s => D.chance β v s.val / x.val s * (D.value β v s.val - v s.val),
        D.finite.model.restrictValuation (D.chance β v) - x.val) := by
  simpa only [D.finite_chance,D.finite_value h] using D.finite.fields β v x

end CQL.InfiniteMenus.Data
