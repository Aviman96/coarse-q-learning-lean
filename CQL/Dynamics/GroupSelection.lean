module

public import CQL.Equilibrium.GroupSupport
public import CQL.Dynamics.HighShift

/-!
# D.5, December 24: total indifference and full support over a fixed menu law

Sufficiency uses the explicit gap threshold for every VE and the December
high-shift threshold for the selected policy. For necessity, the all-zero
baseline is one of the payoff specifications and each proper group has a
crossing menu. The eventual threshold may depend on the payoff table.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- Both conclusions at a fixed shift. The selected equilibrium and
profile are limits of the same unique path at all finite sensitivities. -/
def GroupConclusions (z : ℝ) : Prop :=
  (∀ v q, IsVE (shift T z) v q → ∀ i j, v i = v j) ∧
  ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
    (∀ β u, IsSVE (shift T z) β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
    Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
    IsVE (shift T z) v q ∧ ∀ ω s, s ∈ ω.val → 0 < q.val ω s

theorem group_selection (h : Assumptions T) (strict : StrictGroups T) {z : ℝ}
    (hz : max (groupCutoff T h) (highShiftCutoff T h) < z) : GroupConclusions T z := by
  obtain ⟨hl, hh⟩ := max_lt_iff.mp hz
  obtain ⟨path, v, q, hu, hv, hq, he, b, u, _, _, _, hq'⟩ :=
    selected_of_covariance T h ((covarianceCutoff_le_highShiftCutoff T h).trans_lt hh)
  exact ⟨fun _ _ hve => group_indifference T h strict hve hl,
    path, v, q, hu, hv, hq, he, group_positive T h strict he hl hq'⟩

/-- All unshifted payoff specifications on the very same supported incidences. -/
def withPayoffs (π : Incidence T.support → ℝ) : ReducedTree S where
  support := T.support
  parameters := { T.parameters with payoff := π }

private theorem zero_baseline {z : ℝ} {v : Valuation S} {q : ChoiceProfile T.support}
    (hv : IsVE (shift (withPayoffs T 0) z) v q) (equal : ∀ i j, v i = v j) (i : S)
    (A : Finset S) : groupSelection T q A * v i = z * groupSingleton T A := by
  have he := shifted_value_sum (withPayoffs T 0) hv A
  have hr (j : S) : profileRewardMass (withPayoffs T 0) q j = 0 := by
    refine sum_eq_zero fun ω hω => ?_
    have hp : payoff0 (withPayoffs T 0) ω.val j = 0 :=
      payoff0_of_mem (withPayoffs T 0) ω.property (mem_menusFor.mp hω)
    rw [hp, mul_zero]
  simp only [hr, sum_const_zero, zero_add] at he
  rw [groupSelection, sum_mul]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun s _ => by rw [equal s i]; rfl

/-- One fully supported, indifferent VE for the zero baseline at one positive
shift already forces the strict group inequalities. -/
theorem strictGroups_of_zero (h : Assumptions T) {z : ℝ} (hz : 0 < z)
    {v : Valuation S} {q : ChoiceProfile T.support}
    (hv : IsVE (shift (withPayoffs T 0) z) v q) (equal : ∀ i j, v i = v j)
    (full : ∀ ω s, s ∈ ω.val → 0 < q.val ω s) : StrictGroups T := by
  intro A ha hn
  obtain ⟨i, _⟩ := classes_nonempty T
  have hc := zero_baseline T hv equal i univ
  rw [groupSelection, sum_selectionMass, one_mul] at hc
  change v i = z * singletonProbability T at hc
  have he := zero_baseline T hv equal i A
  rw [hc, mul_left_comm] at he
  have ht := mul_left_cancel₀ hz.ne' he
  rw [← ht, mul_comm (groupSelection T q A)]
  exact mul_lt_mul_of_pos_left (containedMass_lt_selection T h.connected q full ha hn)
    (singletonProbability_range T h).1

/-- The order of quantifiers is essential. For each fixed menu law the
criterion is necessary and sufficient for eventual success for every table. -/
theorem strictGroups_iff_universal (h : Assumptions T) :
    StrictGroups T ↔ ∀ π : Incidence T.support → ℝ, ∃ B : ℝ, ∀ z > B,
      GroupConclusions (withPayoffs T π) z := by
  constructor
  · intro strict π
    let U := withPayoffs T π
    have hu : Assumptions U := ⟨h.two, h.connected, h.singleton⟩
    exact ⟨max (groupCutoff U hu) (highShiftCutoff U hu), fun _ hz =>
      group_selection U hu strict hz⟩
  · intro all
    obtain ⟨B, hb⟩ := all 0
    obtain ⟨z, hz⟩ := exists_gt (max B 0)
    obtain ⟨hB, hp⟩ := max_lt_iff.mp hz
    obtain ⟨he, _, v, q, _, _, _, hv, hf⟩ := hb z hB
    exact strictGroups_of_zero T h hp hv (he v q hv) hf

end CQL.HighSingleton
