module

public import CQL.Bayesian.PlanMixture
import Mathlib.Tactic.Ring

/-!
# Pooled subjective laws

Singleton support makes all objective class frequencies positive,
including for rules that never select a particular class elsewhere.
Rows of the reward array outside available incidences are immaterial.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]

structure Model (T : ReducedTree S) (Y : Type*) [Fintype Y] where
  reward : Y → ℝ
  actual : Menu T.support → S → Law Y
  correct : ∀ ω s, s ∈ ω.val →
    ∑ y, reward y * (actual ω s).mass y = payoff0 T ω.val s
  singleton : ∀ s, {s} ∈ T.support.menus
  subjective : PositiveSimplex (Menu T.support)

namespace Model
variable {T : ReducedTree S} (D : Model T Y)

def beliefsValue (q : S → Law Y) : Valuation S := fun s => ∑ y, D.reward y * (q s).mass y

include D in
theorem selection_floor (σ : ChoiceProfile T.support) (s : S) :
    0 < mass0 T {s} ∧ mass0 T {s} ≤ selectionMass T σ s := by
  let ω : Menu T.support := ⟨{s},D.singleton s⟩
  have he : σ.val ω s = 1 := by simpa [ω] using σ.sum_row ω
  rw [mass0_of_mem T (D.singleton s), selectionMass_eq_sum_univ]
  refine ⟨T.parameters.mass_pos _, ?_⟩
  have h := Finset.single_le_sum (f := fun m => T.parameters.mass m * σ.val m s)
    (fun m _ => mul_nonneg (T.parameters.mass_pos m).le (σ.nonneg m s)) (Finset.mem_univ ω)
  rw [he, mul_one] at h
  exact h

include D in
theorem selected (σ : ChoiceProfile T.support) (s : S) : 0 < selectionMass T σ s :=
  (D.selection_floor σ s).1.trans_le (D.selection_floor σ s).2

def joint (σ : ChoiceProfile T.support) (s : S) (y : Y) : ℝ :=
  ∑ ω, T.parameters.mass ω * σ.val ω s * (D.actual ω s).mass y

theorem joint_nonneg (σ : ChoiceProfile T.support) (s : S) (y : Y) :
    0 ≤ D.joint σ s y :=
  Finset.sum_nonneg fun ω _ => mul_nonneg
    (mul_nonneg (T.parameters.mass_pos ω).le (σ.nonneg ω s)) ((D.actual ω s).nonneg y)

theorem joint_sum (σ : ChoiceProfile T.support) (s : S) :
    ∑ y, D.joint σ s y = selectionMass T σ s := by
  unfold joint
  rw [Finset.sum_comm, selectionMass_eq_sum_univ]
  simp only [← Finset.mul_sum, Law.total, mul_one]

def pool (σ : ChoiceProfile T.support) (s : S) : Law Y where
  mass y := D.joint σ s y / selectionMass T σ s
  nonneg y := div_nonneg (D.joint_nonneg _ _ _) (D.selected σ s).le
  total := by rw [← Finset.sum_div, joint_sum, div_self (D.selected σ s).ne']

def value (σ : ChoiceProfile T.support) := D.beliefsValue (D.pool σ)

theorem pool_mass (σ : ChoiceProfile T.support) (s : S) (y : Y) :
    selectionMass T σ s * (D.pool σ s).mass y = D.joint σ s y :=
  mul_div_cancel₀ _ (D.selected σ s).ne'

theorem pool_positive (σ : ChoiceProfile T.support) (s : S) (y : Y) :
    0 < (D.pool σ s).mass y ↔
      ∃ ω, 0 < σ.val ω s ∧ 0 < (D.actual ω s).mass y := by
  rw [← mul_pos_iff_of_pos_left (D.selected σ s), pool_mass]
  let p : Law (Menu T.support) := ⟨T.parameters.mass, fun ω => (T.parameters.mass_pos ω).le,
    T.parameters.sum_mass⟩
  unfold joint
  simp_rw [mul_assoc]
  rw [p.sum_pos (fun ω => σ.val ω s * (D.actual ω s).mass y)
    (fun ω => mul_nonneg (σ.nonneg ω s) ((D.actual ω s).nonneg y))]
  apply exists_congr
  intro ω
  have hp : 0 < p.mass ω := T.parameters.mass_pos _
  rw [and_iff_right hp]
  constructor
  · intro hm
    exact ⟨pos_of_mul_pos_left hm ((D.actual ω s).nonneg y), pos_of_mul_pos_right hm (σ.nonneg ω s)⟩
  · exact fun h => mul_pos h.1 h.2

theorem balance (σ : ChoiceProfile T.support) (s : S) :
    D.value σ s * selectionMass T σ s = profileRewardMass T σ s := by
  unfold value beliefsValue
  rw [Finset.sum_mul, profileRewardMass_eq_sum_univ]
  calc
    _ = ∑ y, D.reward y * D.joint σ s y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← pool_mass]
      ring
    _ = _ := by
      simp only [joint, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hs : s ∈ ω.val
      · rw [← D.correct ω s hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      · simp [σ.of_notMem ω hs]

theorem equilibrium (σ : ChoiceProfile T.support) :
    IsVE T (D.value σ) σ ↔ Greedy T.support (D.value σ) σ :=
  and_iff_left (D.balance σ)

theorem value_unique {σ : ChoiceProfile T.support} {v : Valuation S} (hv : IsVE T v σ) :
    v = D.value σ := by
  funext s
  exact mul_right_cancel₀ (D.selected σ s).ne' ((hv.2 s).trans (D.balance σ s).symm)

end Model
end CQL.Bayesian
