module

public import CQL.Welfare.ConflictingMenus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A common monotone binary choice rule

Appendix F, lines 3875–3880 and Proposition F.8, equations (F.13)–(F.14)
(lines 4127–4163, PDF pp. 101–102). The rule may be discontinuous.
-/

@[expose] public section

noncomputable section

namespace CQL

/-- All four restrictions on one function used for every pair of classes. -/
structure CommonMonotoneBinaryRule where
  prob : ℝ × ℝ → ℝ
  measurable_prob : Measurable prob
  bounds : ∀ x y, prob (x, y) ∈ Set.Icc 0 1
  mono_first : ∀ y, Monotone fun x => prob (x, y)
  anti_second : ∀ x, Antitone fun y => prob (x, y)
  complementary : ∀ x y, prob (x, y) + prob (y, x) = 1

namespace CommonMonotoneBinaryRule

theorem tie (Q : CommonMonotoneBinaryRule) (x : ℝ) : Q.prob (x, x) = 1 / 2 := by
  linarith [Q.complementary x x]

/-- Every finite nonnegative sensitivity gives an admissible common binary rule. -/
def logitRule (β : Sensitivity) : CommonMonotoneBinaryRule where
  prob := fun z => Real.exp (β * z.1) / (Real.exp (β * z.1) + Real.exp (β * z.2))
  measurable_prob := by fun_prop
  bounds x y := by
    exact ⟨div_nonneg (Real.exp_pos _).le (add_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      (div_le_one (add_pos (Real.exp_pos _) (Real.exp_pos _))).2 (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  mono_first y x z hx := by
    apply (div_le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))).2
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx β.coe_nonneg)
    nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (β * y)).le]
  anti_second x y z hy := by
    apply (div_le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))).2
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy β.coe_nonneg)
    exact mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le
  complementary x y := by
    dsimp
    rw [add_comm (Real.exp (β * y)) (Real.exp (β * x)), ← add_div,
      div_self (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne']

end CommonMonotoneBinaryRule

namespace ConflictingMenus

open Label

/-- The probability of each available class is evaluated at its own score and its rival's score. -/
def binaryProfile (Q : CommonMonotoneBinaryRule) (v : Valuation Label) : ChoiceProfile support :=
  ⟨fun ω s => if ω = menuAC then match s with
      | A => Q.prob (v A, v C)
      | B => 0
      | C => Q.prob (v C, v A)
    else match s with
      | A => 0
      | B => Q.prob (v B, v C)
      | C => Q.prob (v C, v B),
    by
      intro ω
      rcases menu_cases ω with rfl | rfl
      · simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro s
          cases s <;> first | exact (Q.bounds _ _).1 | exact le_rfl
        · intro s hs
          cases s <;> simp_all [menuAC, ac]
        · exact (sum_ac _).trans (Q.complementary _ _)
      · simp only [menuAC_ne_menuBC.symm, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro s
          cases s <;> first | exact (Q.bounds _ _).1 | exact le_rfl
        · intro s hs
          cases s <;> simp_all [menuBC, bc]
        · exact (sum_bc _).trans (Q.complementary _ _)⟩

@[simp] theorem binaryProfile_ac_C (Q : CommonMonotoneBinaryRule) (v : Valuation Label) :
    (binaryProfile Q v).val menuAC C = Q.prob (v C, v A) := by simp [binaryProfile]
@[simp] theorem binaryProfile_bc_C (Q : CommonMonotoneBinaryRule) (v : Valuation Label) :
    (binaryProfile Q v).val menuBC C = Q.prob (v C, v B) := by
  simp [binaryProfile, menuAC_ne_menuBC.symm]

theorem binaryProfile_logit (β : Sensitivity) (v : Valuation Label) :
    binaryProfile (.logitRule β) v = logitProfile support β v := by
  apply Subtype.ext
  funext ω s
  rcases menu_cases ω with rfl | rfl <;> cases s <;>
    simp [binaryProfile, menuAC_ne_menuBC.symm] <;>
    simp [CommonMonotoneBinaryRule.logitRule, logitProfile, logit, logitDenom,
      menuAC, menuBC, ac, bc, add_comm]

namespace Family

variable (P : Family)

/-- The calibrated-ordering ceiling in (F.13). -/
def ceiling : ℝ := max P.outsideValue P.bothCValue

theorem binary_welfare_eq (Q : CommonMonotoneBinaryRule) (v : Valuation Label) :
    welfare P.tree (binaryProfile Q v) =
      P.outsideValue + P.highGain * Q.prob (v C, v A) - P.lowLoss * Q.prob (v C, v B) := by
  rw [P.welfare_eq, binaryProfile_ac_C, binaryProfile_bc_C]

/-- F.8 first part, including score ties and an unrestricted score on C. -/
theorem binary_welfare_le (Q : CommonMonotoneBinaryRule) (v : Valuation Label) (hv : v B ≤ v A) :
    welfare P.tree (binaryProfile Q v) ≤ P.ceiling := by
  let u := Q.prob (v C, v A)
  let w := Q.prob (v C, v B)
  have huw : u ≤ w := Q.anti_second (v C) hv
  have hu : u ∈ Set.Icc 0 1 := Q.bounds _ _
  rw [P.binary_welfare_eq]
  change P.outsideValue + P.highGain * u - P.lowLoss * w ≤ max P.outsideValue P.bothCValue
  calc
    _ ≤ P.outsideValue + (P.highGain - P.lowLoss) * u := by
      linarith [mul_le_mul_of_nonneg_left huw P.lowLoss_pos.le, sub_mul P.highGain P.lowLoss u]
    _ ≤ _ := by
      rcases le_total P.highGain P.lowLoss with h | h
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hu.1)).trans
          (le_max_left _ _)
      · have hb := mul_le_of_le_one_right (sub_nonneg.mpr h) hu.2
        have hle := le_max_right P.outsideValue P.bothCValue
        rw [P.bothCValue_eq] at hle ⊢
        linarith

/-- F.8 second part, the exact strictly positive gap to the true common-score oracle. -/
theorem coarse_gap : coarseWelfare P.tree - P.ceiling = min P.highGain P.lowLoss ∧
    0 < min P.highGain P.lowLoss := by
  refine ⟨?_, lt_min P.highGain_pos P.lowLoss_pos⟩
  rw [P.coarseWelfare_eq, P.efficientValue_eq, ceiling, P.bothCValue_eq]
  rcases le_total P.highGain P.lowLoss with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

end Family
end ConflictingMenus
end CQL
