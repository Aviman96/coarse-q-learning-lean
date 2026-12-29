module

public import CQL.Welfare.OnlineAggregation

/-!
# Availability, homogeneous observations and the two binary rows

These consequences of the primitive experiment identify the source's actual
observations. They do not require positive choice probabilities.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace CQL.OnlineWelfare

variable {Ω S : Type*} [Fintype S] [DecidableEq S] [mΩ : MeasurableSpace Ω]
variable {T : ReducedTree S} {P : Measure Ω} [IsProbabilityMeasure P]

namespace Process

variable (X : Process T P)

/-- The selected class belongs to the actual menu on one full-measure event, even
when feasible profile entries vanish on whole sets of histories. -/
theorem choiceAvailable : ∀ᵐ x ∂P, ∀ k, X.choice k x ∈ (X.menu k x).val := by
  have away (k : ℕ) (s : S) : ∀ᵐ x ∂P, s ∉ (X.menu k x).val → X.choice k x ≠ s := by
    let U : Set Ω := {x | s ∉ (X.menu k x).val}
    have hF : afterDraw (X.H k) (X.menu k) ≤ mΩ := sup_le (X.H.le k) ((X.menuNext k).comap_le.trans (X.H.le (k + 1)))
    have hm : @Measurable Ω _ (afterDraw (X.H k) (X.menu k)) ⊤ (X.menu k) := Measurable.of_comap_le le_sup_right
    have hU : MeasurableSet[afterDraw (X.H k) (X.menu k)] U := hm (MeasurableSpace.measurableSet_top (s := {w : Menu T.support | s ∉ w.val}))
    have hC : MeasurableSet {x | X.choice k x = s} :=
      (X.H.le (k+1)) _ (X.choiceNext k (MeasurableSpace.measurableSet_top (s := {s})))
    have hi : Integrable (atom (X.choice k) s) P := by
      have he : atom (X.choice k) s = {x | X.choice k x = s}.indicator (fun _ : Ω => (1 : ℝ)) := by
        funext x
        by_cases h : X.choice k x = s <;> simp [atom, h]
      rw [he]
      exact (integrable_const (1 : ℝ)).indicator hC
    have hz : (∫ x in U, atom (X.choice k) s x ∂P) = 0 := calc
      _ = ∫ x in U, P[atom (X.choice k) s | afterDraw (X.H k) (X.menu k)] x ∂P := (setIntegral_condExp hF hi hU).symm
      _ = ∫ x in U, (X.profile k x).val (X.menu k x) s ∂P :=
        integral_congr_ae (ae_restrict_of_ae (X.choiceLaw k s))
      _ = ∫ _ in U, (0 : ℝ) ∂P :=
        setIntegral_congr_fun (hF _ hU) fun x hx => (X.profile k x).of_notMem _ hx
      _ = 0 := by simp
    have hn (x : Ω) : 0 ≤ atom (X.choice k) s x := by unfold atom; split <;> norm_num
    have hr := (integral_eq_zero_iff_of_nonneg hn hi.integrableOn).mp hz
    filter_upwards [(ae_restrict_iff' (hF U hU)).mp hr] with x hx hxU hxs
    simpa [atom, hxs] using hx hxU
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (away k))] with x hx k
  by_contra hb
  exact hx k (X.choice k x) hb rfl

/-- Actual observations of a homogeneous class in a deterministic tree. -/
theorem constantObservations_of_homogeneous (hdet : X.DeterministicRewards) {s : S} {c : ℝ}
    (hc : Homogeneous T s c) : X.ConstantObservations s c := by
  filter_upwards [X.choiceAvailable, hdet] with x ha hr k hchoice
  have hm := ha k
  rw [hchoice] at hm
  rw [hr k, hchoice, hc _ hm]

omit [IsProbabilityMeasure P] in
/-- Finite sensitivities may vary arbitrarily with pre-menu information. Evaluating
that date's binary logit gives one common measurable function for all binary menus. -/
theorem UsesLogit.commonBinary {X : Process T P} (h : X.UsesLogit) : X.UsesCommonBinary := by
  obtain ⟨β, hβ, he⟩ := h
  refine ⟨fun k x => .logitRule (β k x), ?_, ?_⟩
  · intro k z
    change Measurable[X.H k] (fun x => Real.exp ((β k x : ℝ) * z.1) /
      (Real.exp ((β k x : ℝ) * z.1) + Real.exp ((β k x : ℝ) * z.2)))
    have hb : Measurable[X.H k] (fun x => (β k x : ℝ)) := measurable_subtype_coe.comp (hβ k)
    exact ((hb.mul_const _).exp).div (((hb.mul_const _).exp).add ((hb.mul_const _).exp))
  · filter_upwards [he] with x hx k w s t hst hw
    rw [hx k]
    simp [logitProfile, logit, logitDenom, CommonMonotoneBinaryRule.logitRule, hw, hst]

end Process

open ConflictingMenus ConflictingMenus.Label

theorem homogeneous_A (F : Family) : Homogeneous F.tree A F.a := by
  intro w hs
  rcases menu_cases w with rfl | rfl
  · exact F.payoff_ac_A
  · exact False.elim ((by decide : A ∉ menuBC.val) hs)

theorem homogeneous_B (F : Family) : Homogeneous F.tree B F.b := by
  intro w hs
  rcases menu_cases w with rfl | rfl
  · exact False.elim ((by decide : B ∉ menuAC.val) hs)
  · exact F.payoff_bc_B

omit [IsProbabilityMeasure P] in
/-- The paper's two-row policy coincides with the existing static profile on
both actual supported menus; probabilities can depend on pre-menu randomization. -/
theorem Process.UsesCommonBinary.familyProfile {F : Family} {X : Process F.tree P}
    (h : X.UsesCommonBinary) : ∃ Q : ℕ → Ω → CommonMonotoneBinaryRule, X.RuleKnown Q ∧
      ∀ᵐ x ∂P, ∀ k, X.profile k x = binaryProfile (Q k x) (X.score k x) := by
  obtain ⟨Q, hQ, rows⟩ := h
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [rows] with x hx k
  apply Subtype.ext
  funext w s
  rcases menu_cases w with rfl | rfl <;> cases s
  · exact (hx k menuAC A C (by decide) (by decide)).trans (by simp [binaryProfile])
  · exact ((X.profile k x).of_notMem _ (by decide : B ∉ menuAC.val)).trans (by simp [binaryProfile])
  · exact (hx k menuAC C A (by decide) (by decide)).trans (binaryProfile_ac_C _ _).symm
  · exact ((X.profile k x).of_notMem _ (by decide : A ∉ menuBC.val)).trans
      (by simp [binaryProfile, menuAC_ne_menuBC.symm])
  · exact (hx k menuBC B C (by decide) (by decide)).trans
      (by simp [binaryProfile, menuAC_ne_menuBC.symm])
  · exact (hx k menuBC C B (by decide) (by decide)).trans (binaryProfile_bc_C _ _).symm

end CQL.OnlineWelfare
