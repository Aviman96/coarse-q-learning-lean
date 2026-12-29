module

public import CQL.Dynamics.SingletonHitBranches
public import CQL.Equilibrium.TiedEstimates
import Mathlib.Tactic.Linarith

/-! December D.12. We use the original coordinates and a growing ball
about t times the negative singleton shares. This keeps both the actual
Jacobian and the original trajectory norms throughout the argument. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Metric
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def shareCenter (a : Selector T.support) : Valuation S := fun i =>
  -singletonShare T (pureProfile a) i

theorem shareCenter_strict (h : Assumptions T) {H : Finset S} {a : Selector T.support}
    (ha : HitSelector T h H a) : IsStrictSelector T.support (shareCenter T a) a := by
  intro ω j hj ne
  exact neg_lt_neg (sub_pos.mp ((hittingGap_pos T h).trans_le (ha.within ω j hj ne)))

theorem shareCenter_error (h : Assumptions T) (a : Selector T.support) (t : ℝ) :
    ‖selectorValues T a (-t) - t • shareCenter T a‖ ≤ magnitude T := by
  apply (pi_norm_le_iff_of_nonneg (magnitude_nonneg T)).mpr
  intro i
  have eq : (selectorValues T a (-t) - t • shareCenter T a) i = baseMean T (pureProfile a) i := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,selectorValues,shareCenter]
    ring
  rw [eq, Real.norm_eq_abs]
  exact abs_le.mpr (baseMean_bounds T h (pureProfile a) i)

/-- The closest-loss average at the share center uses exactly the won
menus, even though the share center need not itself satisfy VE balance. -/
theorem closest_at_selector (h : Assumptions T) {u : Valuation S} {a : Selector T.support}
    (sel : IsStrictSelector T.support u a) (z : ℝ) (i : S) :
    closestAssessment (shift T z) u i = selectorValues T a z i := by
  let U := shift T z
  have cover := coversClasses_of_fullSingletons a h.singleton
  have wins (ω : Menu U.support) := IsStrictSelector.closest_iff_wins_of_covers
    (T := U) sel cover i ω
  have restrict (f : Menu U.support → ℝ) :
      ∑ ω ∈ menusFor U.support i, U.parameters.mass ω * (pureProfile a).val ω i * f ω =
        ∑ ω ∈ closestMenus U u i, U.parameters.mass ω * f ω := by
    rw [← sum_on_closestMenus U u i (fun ω => U.parameters.mass ω * f ω)]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [pureProfile_apply,wins]
    by_cases hw : (a ω).val = i
    · simp [hw]
    · simp [hw,Ne.symm hw]
  have den : selectionMass U (pureProfile a) i = closestMass U u i := by
    simpa only [selectionMass,closestMass,mul_one] using restrict (fun _ => 1)
  apply Eq.symm
  apply (eq_div_iff (closestMass_pos U u i).ne').mpr
  rw [← den,selectorValues_balance T h.singleton]
  exact restrict (fun ω => payoff0 U ω.val i)

theorem shifted_payoff_span {t : ℝ} (ht : 1 ≤ t) (i : S) :
    payoffMax (shift T (-t)) i - payoffMin (shift T (-t)) i ≤ (2 * magnitude T + 1) * t := by
  have each (ω : Menu T.support) (hω : ω ∈ menusFor T.support i) :
      -magnitude T - t ≤ payoff0 (shift T (-t)) ω.val i ∧
        payoff0 (shift T (-t)) ω.val i ≤ magnitude T := by
    obtain ⟨hl,hu⟩ := abs_le.mp (abs_payoff_le T i ω (mem_menusFor.mp hω))
    rw [payoff0_singletonShift]
    split <;> constructor <;> linarith
  have upper : payoffMax (shift T (-t)) i ≤ magnitude T :=
    Finset.sup'_le _ _ (fun ω hω => (each ω hω).2)
  have lower : -magnitude T - t ≤ payoffMin (shift T (-t)) i :=
    Finset.le_inf' _ _ (fun ω hω => (each ω hω).1)
  linarith only [upper,lower,le_mul_of_one_le_right (magnitude_nonneg T) ht]

omit [DecidableEq S] in
theorem scaled_gaps {u : Valuation S} {r η t : ℝ} (ht : 0 < t)
    (gaps : ∀ w ∈ closedBall u r, ∀ i j, u i < u j → η ≤ w j - w i)
    {v : Valuation S} (hv : v ∈ closedBall (t • u) (t*r)) :
    ∀ i j, u i < u j → t*η ≤ v j - v i := by
  have hw : t⁻¹ • v ∈ closedBall u r := by
    rw [mem_closedBall,dist_eq_norm,← show t⁻¹ • (t • u) = u from inv_smul_smul₀ ht.ne' u,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
    exact (dist_eq_norm _ _).symm.trans_le (mem_closedBall.mp hv)
  intro i j hij
  have hg := gaps _ hw i j hij
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub] at hg
  exact (le_inv_mul_iff₀ ht).mp hg

end CQL.HighSingleton
