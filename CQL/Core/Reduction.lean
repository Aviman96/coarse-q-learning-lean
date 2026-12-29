module

public import CQL.Core.ObjectiveReduction
public import CQL.Core.Dynamics
import Mathlib.Tactic.Ring

/-!
# Preservation of expected rewards and both mean fields

Appendix A, Lemma A.1, lines 125–151 (PDF p. 48). The one-step choices
are given by logit on the represented classes. Implementation then uses
the fixed within-class row. The identities here concern means.
-/

@[expose] public section

noncomputable section

namespace CQL.ObjectiveModel

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S)

/-- Restrict scores to the classes available with positive probability. -/
def restrictValuation (v : Valuation S) : Valuation D.ActiveClass := fun s => v s.val

/-- Every valuation on the active classes is the restriction of an original valuation. -/
theorem restrictValuation_surjective : Function.Surjective D.restrictValuation := by
  intro v
  refine ⟨fun s => if hs : s ∈ D.activeLabels then v ⟨s, hs⟩ else 0, ?_⟩
  funext s
  simp [restrictValuation, s.property]

/-- Class choice on a positive-mass physical menu is unaffected by dropping inactive labels. -/
theorem logit_classMenu_of_pos (β : Sensitivity) (v : Valuation S) {ψ : PhysicalMenu A}
    (hψ : 0 < D.mass ψ) (s : D.ActiveClass) :
    logit β (D.restrictValuation v) (D.classMenu ψ) s =
      logit β v (ψ.val.image D.classOf) s.val := by
  have hden : logitDenom β (D.restrictValuation v) (D.classMenu ψ) =
      logitDenom β v (ψ.val.image D.classOf) :=
    Finset.sum_subtype_of_mem (fun r => Real.exp ((β : ℝ) * v r))
      (fun r hr => (D.mem_activeLabels r).2 ⟨ψ, hψ, hr⟩)
  simp only [logit, mem_classMenu, restrictValuation, hden]

/-- Bayes weights inside a supported fiber after conditioning on class choice. -/
theorem posterior_weight {ω : Finset D.ActiveClass} {s : D.ActiveClass}
    (hω : ω ∈ D.reducedSupport.menus) (hs : s ∈ ω) (β : Sensitivity) (v : Valuation S)
    {ψ : PhysicalMenu A} (hψ : ψ.val.image D.classOf = D.originalMenu ω) :
    0 < D.fiberMass ω * logit β v (D.originalMenu ω) s.val ∧
    (D.mass ψ * logit β v (ψ.val.image D.classOf) s.val) /
        (D.fiberMass ω * logit β v (D.originalMenu ω) s.val) = D.mass ψ / D.fiberMass ω := by
  have hs' : s.val ∈ D.originalMenu ω := Finset.mem_map.mpr ⟨s, hs, rfl⟩
  have hlog := (logit_pos_iff β v (D.originalMenu ω) s.val).2 hs'
  rw [hψ]
  exact ⟨mul_pos ((D.mem_reducedSupport _).1 hω) hlog, mul_div_mul_right _ _ hlog.ne'⟩

/-- Weighting physical means by the posterior given the class-menu and chosen
class yields the same incidence payoff at every valuation and finite sensitivity. -/
theorem conditioned_reward_mean {ω : Finset D.ActiveClass} {s : D.ActiveClass}
    (hω : ω ∈ D.reducedSupport.menus) (hs : s ∈ ω) (β : Sensitivity) (v : Valuation S) :
    (∑ ψ : PhysicalMenu A with ψ.val.image D.classOf = D.originalMenu ω,
      ((D.mass ψ * logit β v (ψ.val.image D.classOf) s.val) /
        (D.fiberMass ω * logit β v (D.originalMenu ω) s.val)) *
          physicalMean D.implementation D.mean ψ s.val) = payoff0 D.reducedTree ω s := by
  rw [D.reduced_incidence_mean hω hs, Finset.sum_div]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [(D.posterior_weight hω hs β v (Finset.mem_filter.mp hψ).2).2, div_mul_eq_mul_div]

/-- The probability of choosing a class computed in the original objective model. -/
def physicalPropensity (β : Sensitivity) (v : Valuation S) (s : S) : ℝ :=
  ∑ ψ, D.mass ψ * logit β v (ψ.val.image D.classOf) s

/-- Expected reward contributed by choices of a class in the original objective model. -/
def physicalRewardMass (β : Sensitivity) (v : Valuation S) (s : S) : ℝ :=
  ∑ ψ : PhysicalMenu A with s ∈ ψ.val.image D.classOf,
    D.mass ψ * logit β v (ψ.val.image D.classOf) s * physicalMean D.implementation D.mean ψ s

/-- Conditional reward mean computed before pushing forward to class menus. -/
def physicalAssessment (β : Sensitivity) (v : Valuation S) (s : S) : ℝ :=
  D.physicalRewardMass β v s / D.physicalPropensity β v s

private theorem sum_mass_mul_menu (q : Finset D.ActiveClass → ℝ) :
    ∑ ω : Menu D.reducedSupport, D.fiberMass ω.val * q ω.val =
      ∑ ψ, D.mass ψ * q (D.classMenu ψ) := by
  rw [← D.sum_supported_fibers (fun ψ => D.mass ψ * q (D.classMenu ψ)) (fun _ hz => by simp [hz])]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [fiberMass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ψ hψ => by rw [(D.mem_fiber _ _).1 hψ]

private theorem sum_mass_mul_reward (s : D.ActiveClass) (q : Finset D.ActiveClass → ℝ)
    (hq : ∀ ω, s ∉ ω → q ω = 0) :
    ∑ ω : Menu D.reducedSupport, D.fiberMass ω.val * q ω.val * payoff0 D.reducedTree ω.val s =
      ∑ ψ, D.mass ψ * q (D.classMenu ψ) * physicalMean D.implementation D.mean ψ s.val := by
  rw [← D.sum_supported_fibers
    (fun ψ => D.mass ψ * q (D.classMenu ψ) * physicalMean D.implementation D.mean ψ s.val)
    (fun _ hz => by simp [hz])]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hs : s ∈ ω.val
  · rw [payoff0_of_mem D.reducedTree ω.property hs]
    let m := ∑ ψ ∈ D.fiber ω.val, D.mass ψ * physicalMean D.implementation D.mean ψ s.val
    change D.fiberMass ω.val * q ω.val * (m / D.fiberMass ω.val) = _
    calc
      _ = (m / D.fiberMass ω.val * D.fiberMass ω.val) * q ω.val := by ring
      _ = m * q ω.val := by rw [div_mul_cancel₀ _ ((D.mem_reducedSupport _).1 ω.property).ne']
      _ = _ := by
        dsimp only [m]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ hψ => ?_
        rw [(D.mem_fiber _ _).1 hψ]
        ring
  · rw [hq ω.val hs, mul_zero, zero_mul]
    symm
    exact Finset.sum_eq_zero fun ψ hψ => by rw [(D.mem_fiber _ _).1 hψ, hq _ hs, mul_zero, zero_mul]

private theorem mass_mul_logit_classMenu (β : Sensitivity) (v : Valuation S) (ψ : PhysicalMenu A)
    (s : D.ActiveClass) :
    D.mass ψ * logit β (D.restrictValuation v) (D.classMenu ψ) s =
      D.mass ψ * logit β v (ψ.val.image D.classOf) s.val := by
  rcases (D.mass_nonneg ψ).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [D.logit_classMenu_of_pos β v hp]

/-- The pushforward preserves each selection probability. -/
theorem propensity_reduce (β : Sensitivity) (v : Valuation S) :
    propensity D.reducedTree β (D.restrictValuation v) =
      D.restrictValuation (D.physicalPropensity β v) := by
  funext s
  rw [propensity, selectionMass_eq_sum_univ]
  change (∑ ω : Menu D.reducedSupport, D.fiberMass ω.val * logit β (D.restrictValuation v) ω.val s) =
    ∑ ψ, D.mass ψ * logit β v (ψ.val.image D.classOf) s.val
  rw [D.sum_mass_mul_menu (fun ω => logit β (D.restrictValuation v) ω s)]
  exact Finset.sum_congr rfl fun ψ _ => D.mass_mul_logit_classMenu β v ψ s

/-- Every active class has a positive selection probability in the physical model. -/
theorem physicalPropensity_pos (β : Sensitivity) (v : Valuation S) (s : D.ActiveClass) :
    0 < D.physicalPropensity β v s.val := by
  change 0 < D.restrictValuation (D.physicalPropensity β v) s
  rw [← D.propensity_reduce]
  exact propensity_pos _ _ _ _

/-- The pushforward preserves signed expected-reward contributions. -/
theorem rewardMass_reduce (β : Sensitivity) (v : Valuation S) :
    rewardMass D.reducedTree β (D.restrictValuation v) =
      D.restrictValuation (D.physicalRewardMass β v) := by
  funext s
  rw [rewardMass, profileRewardMass_eq_sum_univ]
  change (∑ ω : Menu D.reducedSupport,
    D.fiberMass ω.val * logit β (D.restrictValuation v) ω.val s * payoff0 D.reducedTree ω.val s) =
      D.physicalRewardMass β v s.val
  rw [D.sum_mass_mul_reward s (fun ω => logit β (D.restrictValuation v) ω s)
    (fun _ hs => logit_of_notMem _ _ hs)]
  simp_rw [D.mass_mul_logit_classMenu]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ψ _ hψ
  have hs : s.val ∉ ψ.val.image D.classOf :=
    fun h => hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp [hs]

/-- Expected rewards conditional on the chosen class are preserved. -/
theorem assessment_reduce (β : Sensitivity) (v : Valuation S) :
    assessment D.reducedTree β (D.restrictValuation v) =
      D.restrictValuation (D.physicalAssessment β v) := by
  unfold assessment
  rw [D.rewardMass_reduce, D.propensity_reduce]
  rfl

theorem normalizedDrift_reduce (β : Sensitivity) (v : Valuation S) :
    normalizedDrift D.reducedTree β (D.restrictValuation v) =
      D.restrictValuation (D.physicalAssessment β v) - D.restrictValuation v := by
  rw [normalizedDrift, D.assessment_reduce]

/-- The joint asynchronous field in valuation-frequency coordinates. -/
theorem jointDrift_reduce (β : Sensitivity) (v : Valuation S) (x : PositiveSimplex D.ActiveClass) :
    jointDrift D.reducedTree β (D.restrictValuation v, x.val) =
      (fun s => D.physicalPropensity β v s.val / x.val s * (D.physicalAssessment β v s.val - v s.val),
        D.restrictValuation (D.physicalPropensity β v) - x.val) := by
  unfold jointDrift
  rw [D.normalizedDrift_reduce, D.propensity_reduce]
  rfl

end CQL.ObjectiveModel
