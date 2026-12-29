module

public import CQL.Welfare.OnlineBounds
public import CQL.Welfare.ObjectiveExample
import Mathlib.Tactic.NormNum

/-!
# No calibrated rule guarantees the informed coarse benchmark on all trees

Main Proposition 4, lines 1128–1137, PDF p. 30. Appendix F.7 and F.9,
lines 4099–4125 and 4232–4246, PDF pp. 101–103. The witness implements
four fixed objective alternatives in two equally probable physical menus.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace CQL.OnlineWelfare

open ConflictingMenus ConflictingMenus.Label ConflictingMenus.Alternative

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- In the F.12 environment, each observed class menu identifies one physical menu. -/
def physicalMenuOf (w : Menu support) : PhysicalMenu Alternative :=
  if w = menuAC then physicalAC else physicalBC

/-- Each selected available class has precisely one implementing alternative. -/
def alternativeOf (w : Menu support) : Label → Alternative
  | A => a₀
  | B => b₀
  | C => if w = menuAC then cH else cL

/-- The observed class-menu cell is implemented by its genuine physical
alternative and yields that alternative's fixed, menu-independent payoff. -/
theorem physical_cell (F : Family) (w : Menu support) (s : Label) (hs : s ∈ w.val) :
    alternativeOf w s ∈ (physicalMenuOf w).val ∧ classOf (alternativeOf w s) = s ∧
      payoff0 F.tree w.val s = F.reward (alternativeOf w s) := by
  rcases menu_cases w with rfl | rfl <;> cases s <;>
    simp_all [physicalMenuOf, alternativeOf, physicalAC, physicalBC, classOf, Family.reward,
      show menuAC.val = ac from rfl, show menuBC.val = bc from rfl,
      menuAC_ne_menuBC.symm, ac, bc] <;>
    first | exact F.payoff_ac_A | exact F.payoff_ac_C | exact F.payoff_bc_B | exact F.payoff_bc_C

/-- The actual run can be read on physical alternatives at every date,
without imposing any condition on its learning rule or restricting its choices. -/
theorem realized_physical_payoff (F : Family) (X : Process F.tree P) (hdet : X.DeterministicRewards) :
    ∀ᵐ x ∂P, ∀ k, let w := X.menu k x
      let a := alternativeOf w (X.choice k x)
      a ∈ (physicalMenuOf w).val ∧ classOf a = X.choice k x ∧ X.reward k x = F.reward a := by
  filter_upwards [X.choiceAvailable, hdet] with x ha hr k
  obtain ⟨hm, hc, hp⟩ := physical_cell F _ _ (ha k)
  exact ⟨hm, hc, (hr k).trans hp⟩

omit [IsProbabilityMeasure P] in
/-- The independent pre-menu probabilities also give the F.7 physical menu
law, including zero mass on every other physical menu. -/
theorem physicalMenuLaw (F : Family) (X : Process F.tree P) (k : ℕ) (ψ : PhysicalMenu Alternative) :
    P[atom (fun x => physicalMenuOf (X.menu k x)) ψ | X.H k] =ᵐ[P] fun _ => F.physicalMass ψ := by
  by_cases ha : ψ = physicalAC
  · subst ψ
    have he : atom (fun x => physicalMenuOf (X.menu k x)) physicalAC = atom (X.menu k) menuAC := by
      funext x
      rcases menu_cases (X.menu k x) with h | h <;>
        simp [atom, h, physicalMenuOf, menuAC_ne_menuBC.symm, physicalAC_ne_physicalBC.symm]
    rw [he]
    simpa [Family.physicalMass, physicalAC_ne_physicalBC] using X.menuLaw k menuAC
  by_cases hb : ψ = physicalBC
  · subst ψ
    have he : atom (fun x => physicalMenuOf (X.menu k x)) physicalBC = atom (X.menu k) menuBC := by
      funext x
      rcases menu_cases (X.menu k x) with h | h <;>
        simp [atom, h, physicalMenuOf, menuAC_ne_menuBC, menuAC_ne_menuBC.symm, physicalAC_ne_physicalBC]
    rw [he]
    simpa [Family.physicalMass, physicalAC_ne_physicalBC.symm, menuAC_ne_menuBC.symm] using X.menuLaw k menuBC
  have he : atom (fun x => physicalMenuOf (X.menu k x)) ψ = 0 := by
    funext x
    rcases menu_cases (X.menu k x) with h | h <;>
      simp [atom, h, physicalMenuOf, menuAC_ne_menuBC.symm, Ne.symm ha, Ne.symm hb]
  simp only [he, condExp_zero, Family.physicalMass, ite_eq_right ha, ite_eq_right hb, add_zero]
  exact .rfl

/-- Numerical witness for every calibrated learner. The second conjunct is the
physical-menu oracle implemented by the ranking B ≻ C ≻ A. -/
theorem illustration_bounds (X : Process illustration.tree P) (hdet : X.DeterministicRewards)
    (hcal : X.CalibratesHomogeneous) (policy : X.UsesCommonBinary ∨ X.UsesLogit) :
    X.Bounds (1 / 2) ∧ coarseWelfare illustration.tree = 7 / 10 ∧
    (illustration.objective (uniformKernel classOf)).fullWelfare = 7 / 10 ∧
    welfare illustration.tree (pureProfile oracleSelector) = 7 / 10 ∧
    coarseWelfare illustration.tree - 1 / 2 = 1 / 5 := by
  have hb := family_bounds_of_calibratesHomogeneous illustration X hdet hcal policy
  rw [illustration_values.2.1] at hb
  exact ⟨hb, illustration_values.1, illustration_full _, illustration_oracle_policy.2.2,
    illustration_values.2.1 ▸ illustration_values.2.2⟩

/-- Main Proposition 4, universal obstruction. An all-trees guarantee would
apply to an actual deterministic run of this very rule on the witness tree. -/
theorem no_universal_calibrated_rule :
    ¬ ∃ R : LearningRule.{v}, R.TotalOnDeterministic ∧ R.Admissible ∧ R.GuaranteesCoarse := by
  rintro ⟨R, total, admissible, guarantee⟩
  obtain ⟨run, hrun, hdet⟩ := total Label illustration.tree
  let := run.space
  let := run.probability
  obtain ⟨hp, hc⟩ := admissible Label illustration.tree run hrun
  have hb := (illustration_bounds run.process hdet hc.homogeneous (.inl hp)).1
  have hg := guarantee Label illustration.tree run hrun
  obtain ⟨x, ⟨_, hx⟩, hgx⟩ := (hb.and hg).exists
  have h := hgx.trans hx
  rw [illustration_values.1, EReal.coe_le_coe_iff] at h
  norm_num at h

end CQL.OnlineWelfare
