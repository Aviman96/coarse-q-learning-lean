import CQL.Core.Dynamics
import CQL.Core.Recursion
import Mathlib.Tactic.NormNum

/-! Kernel-checked examples for the M01 boundary cases in the statement audit, §6. -/

noncomputable section

open Filter
open scoped Topology

namespace CQL.Tests

variable {S : Type*} [Fintype S] [DecidableEq S]

private def fullSupport (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] : MenuSupport S where
  menus := {Finset.univ}
  support_ne := Finset.singleton_nonempty _
  menu_ne _ hω := (Finset.mem_singleton.mp hω) ▸ Finset.univ_nonempty
  covers s := ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ s⟩

private def fullMenu (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    Menu (fullSupport S) :=
  ⟨Finset.univ, Finset.mem_singleton_self _⟩

private theorem fullMenu_eq [Nonempty S] (ω : Menu (fullSupport S)) : ω = fullMenu S :=
  Subtype.ext (Finset.mem_singleton.mp ω.property)

private theorem univ_fullMenu [Nonempty S] :
    (Finset.univ : Finset (Menu (fullSupport S))) = {fullMenu S} := by
  ext ω
  simp [fullMenu_eq ω]

private theorem menusFor_full [Nonempty S] (s : S) :
    menusFor (fullSupport S) s = {fullMenu S} := by
  ext ω
  rw [fullMenu_eq ω]
  simp [fullMenu]

private def fullTree [Nonempty S] (u : Valuation S) : ReducedTree S where
  support := fullSupport S
  parameters :=
    { mass := fun _ => 1
      mass_pos := fun _ => zero_lt_one
      sum_mass := by rw [univ_fullMenu, Finset.sum_singleton]
      payoff := fun i => u i.2.val }

private theorem fullTree_payoff [Nonempty S] (u : Valuation S) (ω : Menu (fullSupport S)) (s : S) :
    payoff0 (fullTree u) ω.val s = u s := by
  apply payoff0_of_mem (fullTree u) ω.property
  rw [fullMenu_eq ω]
  exact Finset.mem_univ _

private theorem fullTree_box [Nonempty S] (u : Valuation S) : payoffBox (fullTree u) = {u} := by
  have hmin : payoffMin (fullTree u) = u := by
    funext s
    exact Finset.inf'_eq_of_forall _ _ (fun ω _ => fullTree_payoff u ω s)
  have hmax : payoffMax (fullTree u) = u := by
    funext s
    exact Finset.sup'_eq_of_forall _ _ (fun ω _ => fullTree_payoff u ω s)
  simp [payoffBox, hmin, hmax]

private theorem fullTree_assessment [Nonempty S] (u : Valuation S) (β : Sensitivity)
    (v : Valuation S) : assessment (fullTree u) β v = u := by
  have h := assessment_mem_payoffBox (fullTree u) β v
  rwa [fullTree_box, Set.mem_singleton_iff] at h

/-- Every finite sensitivity is permitted on the one-class, one-payoff model. -/
theorem oneClass (c : ℝ) (β : Sensitivity) (v : Valuation Unit) :
    let T := fullTree (fun _ : Unit => c)
    propensity T β v () = 1 ∧ conditionalWeight T β v () (fullMenu Unit) = 1 ∧
      assessment T β v () = c ∧ payoffBox T = {fun _ => c} ∧
      Module.finrank ℝ (frequencyTangent Unit) = 0 := by
  let T := fullTree (fun _ : Unit => c)
  refine ⟨?_, ?_, congrFun (fullTree_assessment _ _ _) (), fullTree_box _, ?_⟩
  · simpa using sum_propensity T β v
  · let f : Menu (fullSupport Unit) → ℝ := fun ω => conditionalWeight T β v () ω
    have h : ∑ ω, f ω = 1 := sum_conditionalWeight_univ T β v ()
    rw [univ_fullMenu, Finset.sum_singleton] at h
    exact h
  · simp [finrank_frequencyTangent]

private def pairTree (H : MenuSupport S) (h : H.menus.card = 2)
    (u : Finset S → Valuation S) : ReducedTree S where
  support := H
  parameters :=
    { mass := fun _ => 1 / 2
      mass_pos := fun _ => by norm_num
      sum_mass := by norm_num [Menu, h]
      payoff := fun i => u i.1.val i.2.val }

private def mixedSupport : MenuSupport Bool where
  menus := {{false}, {false, true}}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

private def mixedTree : ReducedTree Bool :=
  pairTree mixedSupport (by decide)
    (fun ω s => if ω = {false} ∧ s = false then 1 else 0)

private def mixedSolo : Menu mixedTree.support := ⟨{false}, by decide⟩
private def mixedBoth : Menu mixedTree.support := ⟨{false, true}, by decide⟩

private theorem mixed_mass (ω : Menu mixedTree.support) : mixedTree.parameters.mass ω = 1 / 2 :=
  rfl

private theorem mixed_sum (f : Menu mixedTree.support → ℝ) :
    ∑ ω, f ω = f mixedSolo + f mixedBoth := by
  rw [show (Finset.univ : Finset (Menu mixedTree.support)) = {mixedSolo, mixedBoth} by decide]
  exact Finset.sum_pair (by decide)

private theorem mixed_propensity_zero (v : Valuation Bool) :
    propensity mixedTree 0 v false = 3 / 4 ∧ propensity mixedTree 0 v true = 1 / 4 := by
  constructor <;> unfold propensity <;> rw [selectionMass_eq_sum_univ, mixed_sum] <;>
    norm_num [mixed_mass, logitProfile, mixedSolo, mixedBoth]

/-- At zero sensitivity, conditioning on the chosen class changes the menu distribution. -/
theorem zeroSensitivity (v : Valuation Bool) :
    propensity mixedTree 0 v false = 3 / 4 ∧ propensity mixedTree 0 v true = 1 / 4 ∧
      conditionalWeight mixedTree 0 v false mixedSolo = 2 / 3 ∧
      conditionalWeight mixedTree 0 v false mixedBoth = 1 / 3 ∧
      assessment mixedTree 0 v false = 2 / 3 ∧ mass0 mixedTree {true} = 0 := by
  obtain ⟨ha, hb⟩ := mixed_propensity_zero v
  refine ⟨ha, hb, ?_, ?_, ?_, mass0_of_notMem _ (by decide)⟩
  · change (1 / 2 : ℝ) * logit 0 v {false} false / propensity mixedTree 0 v false = _
    rw [ha]
    norm_num
  · change (1 / 2 : ℝ) * logit 0 v {false, true} false / propensity mixedTree 0 v false = _
    rw [ha]
    norm_num
  · change rewardMass mixedTree 0 v false / propensity mixedTree 0 v false = _
    rw [ha]
    unfold rewardMass
    rw [profileRewardMass_eq_sum_univ, mixed_sum]
    have hs : payoff0 mixedTree mixedSolo.val false = 1 := by
      rw [payoff0_of_mem mixedTree mixedSolo.property (by decide : false ∈ mixedSolo.val)]
      change (if ({false} : Finset Bool) = {false} ∧ false = false then (1 : ℝ) else 0) = 1
      simp
    have hb' : payoff0 mixedTree mixedBoth.val false = 0 := by
      rw [payoff0_of_mem mixedTree mixedBoth.property (by decide : false ∈ mixedBoth.val)]
      change (if ({false, true} : Finset Bool) = {false} ∧ false = false then (1 : ℝ) else 0) = 0
      simp [show ({false, true} : Finset Bool) ≠ {false} by decide]
    rw [hs, hb']
    norm_num [mixed_mass, logitProfile, mixedSolo]

private def binaryPayoff : Valuation Bool := fun s => if s then 0 else 1
private def offPath : Valuation Bool := fun s => if s then -5 else 1
private def binaryTree := fullTree binaryPayoff

private def chooseA : Selector binaryTree.support := fun ω => ⟨false, by
  rw [fullMenu_eq ω]
  exact Finset.mem_univ _⟩

private theorem chooseA_strict : IsStrictSelector binaryTree.support offPath chooseA := by
  intro ω s _ hs
  cases s with
  | false => exact (hs rfl).elim
  | true => norm_num [offPath, chooseA]

private theorem binary_selection (s : Bool) :
    selectionMass binaryTree (pureProfile chooseA) s = if s = false then 1 else 0 := by
  change (∑ ω ∈ menusFor (fullSupport Bool) s, 1 * (pureProfile chooseA).val ω s) = _
  rw [menusFor_full, Finset.sum_singleton, one_mul]
  rfl

private theorem binary_reward (s : Bool) :
    profileRewardMass binaryTree (pureProfile chooseA) s =
      (if s = false then 1 else 0) * binaryPayoff s := by
  change (∑ ω ∈ menusFor (fullSupport Bool) s,
    1 * (pureProfile chooseA).val ω s * payoff0 (fullTree binaryPayoff) ω.val s) = _
  rw [menusFor_full, Finset.sum_singleton, one_mul, fullTree_payoff]
  rfl

/-- Greedy balance leaves the losing coordinate free. Its closest-menu payoff is zero. -/
theorem neverChosen :
    IsStrictVE binaryTree offPath ∧ offPath ∉ payoffBox binaryTree ∧
      selectionMass binaryTree (pureProfile chooseA) true = 0 ∧
      profileRewardMass binaryTree (pureProfile chooseA) true = 0 ∧
      closestAssessment binaryTree offPath true = 0 := by
  refine ⟨⟨chooseA, chooseA_strict, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨(chooseA_strict.greedy_iff _).2 rfl, fun s => ?_⟩
    rw [binary_selection, binary_reward]
    cases s <;> norm_num [offPath, binaryPayoff]
  · rintro a ⟨ω, rfl⟩ b ⟨ν, rfl⟩ _
    rfl
  · rw [binaryTree, fullTree_box, Set.mem_singleton_iff]
    intro heq
    have h := congrFun heq true
    norm_num [offPath, binaryPayoff] at h
  · simp [binary_selection]
  · simp [binary_reward]
  · have h (ω : Menu binaryTree.support) : payoff0 binaryTree ω.val true = 0 :=
      fullTree_payoff binaryPayoff ω true
    simp [closestAssessment, h]

/-- On the same binary tree the payoff vector is an SVE for all finite sensitivities and an LSVE. -/
theorem binarySmoothAndLimit :
    (∀ β, IsSVE binaryTree β binaryPayoff) ∧ IsLSVE binaryTree binaryPayoff := by
  have hsve (β : Sensitivity) : IsSVE binaryTree β binaryPayoff :=
    (fullTree_assessment binaryPayoff β binaryPayoff).symm
  exact ⟨hsve, (fun n : ℕ => (n : Sensitivity)), (fun _ => binaryPayoff),
    tendsto_natCast_atTop_atTop, (fun _ => hsve _), tendsto_const_nhds⟩

private def pairRow (b : Bool) : Finset (Bool × Bool) := {(b, false), (b, true)}

private def splitSupport : MenuSupport (Bool × Bool) where
  menus := {pairRow false, pairRow true}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

private def splitTree : ReducedTree (Bool × Bool) :=
  pairTree splitSupport (by decide) (fun _ _ => 0)

/-- Two disjoint binary menus have no singleton or cross-component rows.
All four finite-sensitivity propensities are positive, and the zero rewards give target zero. -/
theorem disconnected (β : Sensitivity) (v : Valuation (Bool × Bool)) :
    (∀ s, mass0 splitTree {s} = 0) ∧
      (∀ i j, mass0 splitTree {(false, i), (true, j)} = 0) ∧
      (∀ s, 0 < propensity splitTree β v s) ∧ assessment splitTree β v = 0 := by
  refine ⟨?_, ?_, propensity_pos _ _ _, ?_⟩
  · intro s
    apply mass0_of_notMem
    revert s
    decide
  · intro i j
    apply mass0_of_notMem
    revert i j
    decide
  · funext s
    rw [assessment_eq_weightedSum]
    apply Finset.sum_eq_zero
    intro ω hω
    have h : payoff0 splitTree ω.val s = 0 :=
      payoff0_of_mem splitTree ω.property (mem_menusFor.mp hω)
    rw [h, mul_zero]

/-- Logit in either component is invariant under separate componentwise constants. -/
theorem disconnectedShift (β : Sensitivity) (v : Valuation (Bool × Bool))
    (c : Bool → ℝ) (b : Bool) (s : Bool × Bool) :
    logit β (fun r => v r + c r.1) (pairRow b) s = logit β v (pairRow b) s := by
  have hr {r : Bool × Bool} (hr : r ∈ pairRow b) : r.1 = b := by
    simp only [pairRow, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> rfl
  rw [← logit_add_const β v (c b) (pairRow b) s]
  by_cases hs : s ∈ pairRow b
  · rw [logit_of_mem _ _ hs, logit_of_mem _ _ hs, hr hs]
    congr 1
    apply Finset.sum_congr rfl
    intro r h
    change Real.exp (β * (v r + c r.1)) = Real.exp (β * (v r + c b))
    rw [hr h]
  · simp [hs]

private def prior : Prior Bool := ⟨fun s => if s then 3 else 1, by
  intro s
  cases s <;> norm_num⟩
private def initial : Valuation Bool := fun s => if s then -1 else 2
private def choices : ℕ → Bool := fun _ => false
private def rewards : ℕ → ℝ := fun _ => 6

/-- The first observation has a class gain of one half and a common gain of one fifth. -/
theorem firstHarmonicStep :
    visitsBefore choices 0 false = 0 ∧ visitsBefore choices 1 false = 1 ∧
      visitsBefore choices 1 true = 0 ∧
      learningFrequency prior choices 0 false = 1 / 4 ∧
      learningFrequency prior choices 0 true = 3 / 4 ∧
      gain prior choices 0 false = 1 / 2 ∧ commonGain prior 0 = 1 / 5 ∧
      learningValuation prior initial choices rewards 1 false = 4 ∧
      learningValuation prior initial choices rewards 1 true = -1 ∧
      learningFrequency prior choices 1 false = 2 / 5 ∧
      learningFrequency prior choices 1 true = 3 / 5 ∧
      learningStatistic prior initial choices rewards 1 false = 8 / 5 ∧
      learningStatistic prior initial choices rewards 1 true = -3 / 5 ∧
      learningClock prior 0 = 0 ∧ learningClock prior 1 = 1 / 5 := by
  norm_num [visitsBefore, learningFrequency, learningValuation, learningStatistic, visitIndicator,
    gain, commonGain, learningClock, priorMass, prior, choices, rewards, initial, Fintype.sum_bool]

/-- The conditional prediction error, the joint valuation velocity, the sufficient-statistic
velocity and the exact pre-menu mean increment are four different numbers in this state. -/
theorem distinctDrifts :
    let x := learningFrequency prior choices 0
    normalizedDrift mixedTree 0 0 false = 2 / 3 ∧
      (jointDrift mixedTree 0 (0, x)).1 false = 2 ∧
      (jointDrift mixedTree 0 (0, x)).2 false = 1 / 2 ∧
      (sufficientDrift mixedTree 0 (x, 0)).1 false = 1 / 2 ∧
      (sufficientDrift mixedTree 0 (x, 0)).2 false = 1 / 2 ∧
      meanValuationIncrement mixedTree 0 prior choices 0 0 false = 1 / 4 := by
  obtain ⟨ha, _, _, _, hg, _⟩ := zeroSensitivity (0 : Valuation Bool)
  have hr := (assessment_mul_propensity mixedTree 0 0 false).symm
  rw [hg, ha] at hr
  have hz (x : Valuation Bool) : (0 : Valuation Bool) / x = 0 := by
    funext s
    exact zero_div (x s)
  norm_num [normalizedDrift, jointDrift, sufficientDrift, meanValuationIncrement, learningFrequency,
    gain, priorMass, prior, visitsBefore, Fintype.sum_bool, hz, ha, hg, hr]

#check IsVE
#check IsSVEPair
#check IsLSVE
#check IsStrictVE
#check closestAssessment
#check IsJointTrajectoryOn
#check meanValuationIncrement

end CQL.Tests
