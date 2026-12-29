module

public import CQL.Core.ReducedTree
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Choice profiles on the reduced tree

Appendix B, lines 717–731, equation (B.3), PDF p. 55. Each supported
menu has its own distribution on the available classes.
-/

@[expose] public section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev RawProfile (H : MenuSupport S) := Menu H → S → ℝ

def Feasible {H : MenuSupport S} (q : RawProfile H) : Prop :=
  ∀ ω, (∀ s, 0 ≤ q ω s) ∧ (∀ s ∉ ω.val, q ω s = 0) ∧ ∑ s ∈ ω.val, q ω s = 1

abbrev ChoiceProfile (H : MenuSupport S) := {q : RawProfile H // Feasible q}

abbrev Selector (H : MenuSupport S) := (ω : Menu H) → {s : S // s ∈ ω.val}

namespace ChoiceProfile

variable {H : MenuSupport S} (q : ChoiceProfile H) (ω : Menu H)

theorem nonneg (s : S) : 0 ≤ q.val ω s := (q.property ω).1 s

theorem of_notMem {s : S} (hs : s ∉ ω.val) : q.val ω s = 0 := (q.property ω).2.1 s hs

theorem sum_row : ∑ s ∈ ω.val, q.val ω s = 1 := (q.property ω).2.2

theorem sum_row_univ : ∑ s, q.val ω s = 1 := by
  rw [← q.sum_row ω]
  exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hs => q.of_notMem ω hs).symm

theorem le_one (s : S) : q.val ω s ≤ 1 :=
  (Finset.single_le_sum (fun r _ => q.nonneg ω r) (Finset.mem_univ s)).trans_eq (q.sum_row_univ ω)

end ChoiceProfile

/-- Every row places unit probability on its selected member. -/
def pureProfile {H : MenuSupport S} (a : Selector H) : ChoiceProfile H :=
  ⟨fun ω s => if s = (a ω).val then 1 else 0, by
    intro ω
    refine ⟨fun s => ?_, fun s hs => ?_, ?_⟩
    · by_cases h : s = (a ω).val <;> simp [h]
    · have hne : s ≠ (a ω).val := fun e => hs (e ▸ (a ω).property)
      simp [hne]
    · exact Finset.sum_ite_eq_of_mem' _ _ (fun _ => 1) (a ω).property⟩

@[simp] theorem pureProfile_apply {H : MenuSupport S} (a : Selector H) (ω : Menu H) (s : S) :
    (pureProfile a).val ω s = if s = (a ω).val then 1 else 0 := rfl

noncomputable section

/-- Marginal probability of selecting a class under an arbitrary feasible profile. -/
def selectionMass (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) : ℝ :=
  ∑ ω ∈ menusFor T.support s, T.parameters.mass ω * q.val ω s

/-- Unconditional contribution to reward from choices of class `s`. -/
def profileRewardMass (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) : ℝ :=
  ∑ ω ∈ menusFor T.support s, T.parameters.mass ω * q.val ω s * payoff0 T ω.val s

theorem selectionMass_eq_sum_univ (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) :
    selectionMass T q s = ∑ ω, T.parameters.mass ω * q.val ω s := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ω _ hω
  simp [q.of_notMem ω (mt mem_menusFor.mpr hω)]

theorem profileRewardMass_eq_sum_univ (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) :
    profileRewardMass T q s = ∑ ω, T.parameters.mass ω * q.val ω s * payoff0 T ω.val s := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ω _ hω
  simp [q.of_notMem ω (mt mem_menusFor.mpr hω)]

theorem selectionMass_nonneg (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) :
    0 ≤ selectionMass T q s :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s)

theorem selectionMass_le_availability (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) :
    selectionMass T q s ≤ availability T s :=
  Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (T.parameters.mass_pos ω).le (q.le_one ω s)

theorem selectionMass_bounds (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) :
    0 ≤ selectionMass T q s ∧ selectionMass T q s ≤ availability T s ∧ availability T s ≤ 1 :=
  ⟨selectionMass_nonneg T q s, selectionMass_le_availability T q s, availability_le_one T s⟩

theorem sum_selectionMass (T : ReducedTree S) (q : ChoiceProfile T.support) :
    ∑ s, selectionMass T q s = 1 := by
  simp_rw [selectionMass_eq_sum_univ]
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, q.sum_row_univ, mul_one] using T.parameters.sum_mass

theorem selectionMass_eq_zero_iff (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S) :
    selectionMass T q s = 0 ↔ ∀ ω ∈ menusFor T.support s, q.val ω s = 0 := by
  unfold selectionMass
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
    mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s)]
  constructor
  · intro h ω hω
    exact (mul_eq_zero.mp (h ω hω)).resolve_left (T.parameters.mass_pos ω).ne'
  · intro h ω hω
    simp [h ω hω]

theorem profileRewardMass_of_zero (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S)
    (h : selectionMass T q s = 0) : profileRewardMass T q s = 0 := by
  apply Finset.sum_eq_zero
  intro ω hω
  simp [(selectionMass_eq_zero_iff T q s).mp h ω hω]

/-- A zero-frequency class satisfies the balance equation at every real valuation. -/
theorem balance_of_zero (T : ReducedTree S) (q : ChoiceProfile T.support) (s : S)
    (h : selectionMass T q s = 0) (value : ℝ) :
    value * selectionMass T q s = profileRewardMass T q s := by
  rw [h, mul_zero, profileRewardMass_of_zero T q s h]

/-- Appendix B, equation (B.3) and its zero-frequency convention (lines 722–729). -/
theorem balance_iff_positiveMass_consistency (T : ReducedTree S) (v : Valuation S)
    (q : ChoiceProfile T.support) :
    (∀ s, v s * selectionMass T q s = profileRewardMass T q s) ↔
      ∀ s, 0 < selectionMass T q s → v s = profileRewardMass T q s / selectionMass T q s := by
  constructor
  · intro h s hs
    exact (eq_div_iff hs.ne').mpr (h s)
  · intro h s
    rcases (selectionMass_nonneg T q s).eq_or_lt with hz | hp
    · exact balance_of_zero T q s hz.symm (v s)
    · exact (eq_div_iff hp.ne').mp (h s hp)

end
end CQL
