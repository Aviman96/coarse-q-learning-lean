module

public import CQL.MenuRewards.Mass

/-!
# Reduction and the two mean fields on original labels

All the expressions on the right use original menu probabilities and
the aggregate of menu-specific means. The valuation argument never
acquires a coordinate for the physical menu.
-/

@[expose] public section
noncomputable section

namespace CQL.MenuRewards.Data

variable {A S : Type*} [DecidableEq A] [Fintype A] [DecidableEq S] (D : Data A S)

def probabilityOf (w : Finset S) : ℝ :=
  ∑ p : PhysicalMenu A with p.val.image D.label = w, D.mass p

def payoff (w : Finset S) (s : S) : ℝ :=
  (∑ p : PhysicalMenu A with p.val.image D.label = w, D.mass p * D.average p s) /
    D.probabilityOf w

def chance (β : Sensitivity) (v : Valuation S) (s : S) : ℝ :=
  ∑ p, D.mass p * logit β v (p.val.image D.label) s

def contribution (β : Sensitivity) (v : Valuation S) (s : S) : ℝ :=
  ∑ p : PhysicalMenu A with s ∈ p.val.image D.label,
    D.mass p * logit β v (p.val.image D.label) s * D.average p s

def value (β : Sensitivity) (v : Valuation S) (s : S) : ℝ :=
  D.contribution β v s / D.chance β v s

theorem physical_probability (β : Sensitivity) (v : Valuation S) :
    D.model.physicalPropensity β v = D.chance β v := by
  funext s
  exact (D.integrate (fun q => logit β v (q.val.image D.model.classOf) s)).trans
    (Finset.sum_congr rfl fun p _ => by rw [D.menu_eq])

theorem physical_contribution (β : Sensitivity) (v : Valuation S) :
    D.model.physicalRewardMass β v = D.contribution β v := by
  funext s
  rw [ObjectiveModel.physicalRewardMass,contribution,Finset.sum_filter,Finset.sum_filter]
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q h
    simp [show D.model.mass q = 0 from h]
  · simp only [D.menu_eq,D.representative_mean,show D.model.mass (liftMenu p) = D.mass p
      from D.weight_lift p]

theorem physical_value (β : Sensitivity) (v : Valuation S) :
    D.model.physicalAssessment β v = D.value β v := by
  funext s
  rw [ObjectiveModel.physicalAssessment,D.physical_contribution,D.physical_probability,value]

variable [Fintype S]

theorem mass_reduction (w : Finset D.model.ActiveClass) :
    mass0 D.model.reducedTree w = D.probabilityOf (D.model.originalMenu w) := by
  rw [D.model.reduced_mass0_original,probabilityOf,Finset.sum_filter,Finset.sum_filter]
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q h
    simp [show D.model.mass q = 0 from h]
  · rw [D.menu_eq,show D.model.mass (liftMenu p) = D.mass p from D.weight_lift p]

theorem mean_reduction {w : Finset D.model.ActiveClass} {s : D.model.ActiveClass}
    (hw : w ∈ D.model.reducedSupport.menus) (hs : s ∈ w) :
    payoff0 D.model.reducedTree w s = D.payoff (D.model.originalMenu w) s.val := by
  rw [D.model.reduced_incidence_mean hw hs,payoff,← D.mass_reduction,D.model.reduced_mass0,
    Finset.sum_filter,Finset.sum_filter]
  refine congrArg (· / _) ?_
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q h
    simp [show D.model.mass q = 0 from h]
  · rw [D.menu_eq,D.representative_mean,show D.model.mass (liftMenu p) = D.mass p
      from D.weight_lift p]

theorem reduce (β : Sensitivity) (v : Valuation S) :
    let T := D.model.reducedTree
    let V := D.model.restrictValuation v
    propensity T β V = D.model.restrictValuation (D.chance β v) ∧
    rewardMass T β V = D.model.restrictValuation (D.contribution β v) ∧
    assessment T β V = D.model.restrictValuation (D.value β v) := by
  dsimp only
  rw [D.model.propensity_reduce,D.model.rewardMass_reduce,D.model.assessment_reduce,
    D.physical_probability,D.physical_contribution,D.physical_value]
  exact ⟨rfl,rfl,rfl⟩

theorem fields (β : Sensitivity) (v : Valuation S) (x : PositiveSimplex D.model.ActiveClass) :
    let T := D.model.reducedTree
    let V := D.model.restrictValuation v
    normalizedDrift T β V = D.model.restrictValuation (D.value β v) - V ∧
    jointDrift T β (V,x.val) =
      (fun s => D.chance β v s.val / x.val s * (D.value β v s.val - v s.val),
        D.model.restrictValuation (D.chance β v) - x.val) := by
  dsimp only
  rw [D.model.normalizedDrift_reduce,D.model.jointDrift_reduce,
    D.physical_probability,D.physical_value]
  exact ⟨rfl,rfl⟩

end CQL.MenuRewards.Data
