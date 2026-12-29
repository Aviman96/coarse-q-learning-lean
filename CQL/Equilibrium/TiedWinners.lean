module

public import CQL.Equilibrium.TiedWeights

/-! December 24, Appendix B.5, (B.11)–(B.13), physical pp. 68–69.
The coverage calculation only needs a winning menu for the current coordinate. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {u : Valuation S} {a : Selector T.support}

/-- Every winning class has minimum loss zero. No other class has to win. -/
theorem IsStrictSelector.closest_iff_wins_of_winner (ha : IsStrictSelector T.support u a)
    {s : S} (hs : s ∈ WinningClasses a) (ω : Menu T.support) :
    ω ∈ closestMenus T u s ↔ (a ω).val = s := by
  obtain ⟨ν, hν⟩ := hs
  change (a ν).val = s at hν
  rw [ha.mem_closestMenus_iff]
  constructor
  · rintro ⟨hw, hmin⟩
    have h := hmin ν (hν ▸ (a ν).property)
    rw [hν] at h
    by_contra hne
    exact (ha ω s hw (Ne.symm hne)).not_ge h
  · rintro rfl
    refine ⟨(a ω).property, fun μ hμ => ?_⟩
    exact ((ha.maximizes_iff μ _).mpr rfl).2 _ hμ

/-- VE balance identifies the closest assessment at each winning class separately.
No restriction is placed on the valuations of classes that never win. -/
theorem IsStrictSelector.closestAssessment_eq_of_winner (ha : IsStrictSelector T.support u a)
    (he : u ∈ veSet T) {s : S} (hs : s ∈ WinningClasses a) :
    closestAssessment T u s = u s := by
  obtain ⟨q, hq⟩ := he
  have hp := (ha.greedy_iff q).mp hq.1
  have restrict (f : Menu T.support → ℝ) :
      ∑ ω ∈ menusFor T.support s, T.parameters.mass ω * q.val ω s * f ω =
        ∑ ω ∈ closestMenus T u s, T.parameters.mass ω * f ω := by
    rw [← sum_on_closestMenus T u s (fun ω => T.parameters.mass ω * f ω)]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [hp, pureProfile_apply, ha.closest_iff_wins_of_winner hs ω]
    by_cases hw : (a ω).val = s
    · simp [hw]
    · simp [hw, Ne.symm hw]
  have den : selectionMass T q s = closestMass T u s := by
    simpa only [selectionMass, closestMass, mul_one] using restrict (fun _ => 1)
  apply Eq.symm
  apply (eq_div_iff (closestMass_pos T u s).ne').mpr
  rw [← den, hq.2 s]
  exact restrict (fun ω => payoff0 T ω.val s)

/-- One weight bound applies at the center for every class, and throughout the gap
region for each class that wins somewhere. The second case invokes the original
one-label estimate only for that winning class. -/
theorem IsStrictSelector.tied_weight_bounds (ha : IsStrictSelector T.support u a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η : ℝ}, 0 < η → ∀ (β : Sensitivity) (v : Valuation S),
      (∀ i j, u i < u j → η ≤ v j - v i) → ∀ s : S, v = u ∨ s ∈ WinningClasses a →
        (∑ ω ∈ menusFor T.support s,
          |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) ≤
            B * Real.exp (-((β : ℝ) * η)) := by
  let n : ℝ := Fintype.card S
  let c (s : S) := max (2 * n / closestMass T u s) (2 * n ^ 2 / closestMass T u s)
  refine ⟨1 + ‖c‖, by positivity, fun {η} hη β v hg s hs => ?_⟩
  have hB : c s ≤ 1 + ‖c‖ :=
    (le_abs_self _).trans ((norm_le_pi_norm c s).trans (le_add_of_nonneg_left zero_le_one))
  have hE := (Real.exp_pos (-((β : ℝ) * η))).le
  rcases hs with rfl | hs
  · exact (ha.conditionalWeight_error_at_center hg β s).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hB) hE)
  · have hclosest := fun ω (_ : ω ∈ menusFor T.support s) =>
      ha.closest_iff_wins_of_winner hs ω
    have hoff : ∀ ω ∈ menusFor T.support s, (a ω).val ≠ s → u s < u (a ω).val :=
      fun ω hw hne => ha ω s (mem_menusFor.mp hw) (Ne.symm hne)
    exact (ha.conditionalWeight_error hη hg s s hclosest hoff β).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hB) hE)

end CQL
