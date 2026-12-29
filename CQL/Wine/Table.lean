module

public import CQL.Core.Equilibrium
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Bordeaux and Chianti table

December 24, Figure 2 and lines 716–737, 3901–3916. Coordinates 0 and 1
refer to Bordeaux and Chianti, respectively. Computing both selection and
reward masses for arbitrary feasible policies also covers the strict VE
calculations and the welfare comparison in Appendix F.6.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Set

abbrev Label := Fin 2

def support : MenuSupport Label where
  menus := {{0, 1}, {0}, {1}}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

def pair : Menu support := ⟨{0, 1}, by decide⟩
def soloB : Menu support := ⟨{0}, by decide⟩
def soloC : Menu support := ⟨{1}, by decide⟩

theorem rows (ω : Menu support) : ω = pair ∨ ω = soloB ∨ ω = soloC := by
  revert ω
  decide

private theorem sum_rows (f : Menu support → ℝ) :
    ∑ ω, f ω = f pair + f soloB + f soloC := by
  rw [show (Finset.univ : Finset (Menu support)) = {pair, soloB, soloC} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

def tree (z : ℝ) : ReducedTree Label where
  support := support
  parameters := {
    mass := fun _ => 1 / 3
    mass_pos := fun _ => by norm_num
    sum_mass := by rw [sum_rows]; norm_num
    payoff := fun i => if i.1.val = pair.val then ![2, 1] i.2.val else z }

theorem table (z : ℝ) :
    (tree z).support.menus = {{0, 1}, {0}, {1}} ∧
    (∀ ω, (tree z).parameters.mass ω = 1 / 3) ∧
    payoff0 (tree z) {0, 1} = ![2, 1] ∧
    payoff0 (tree z) {0} 0 = z ∧ payoff0 (tree z) {1} 1 = z := by
  refine ⟨rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> rw [payoff0_of_mem _ (by change _ ∈ support.menus; decide) (by decide)] <;> rfl
  · rw [payoff0_of_mem _ (by change _ ∈ support.menus; decide) (by decide)]
    rfl
  · rw [payoff0_of_mem _ (by change _ ∈ support.menus; decide) (by decide)]
    rfl

theorem profile_rows (p : ChoiceProfile support) :
    p.val pair 1 = 1 - p.val pair 0 ∧
    p.val soloB 0 = 1 ∧ p.val soloB 1 = 0 ∧ p.val soloC 0 = 0 ∧ p.val soloC 1 = 1 := by
  have h := p.sum_row_univ pair
  rw [Fin.sum_univ_two] at h
  exact ⟨by linarith, by simpa [soloB] using p.sum_row soloB, p.of_notMem soloB (by decide),
    p.of_notMem soloC (by decide), by simpa [soloC] using p.sum_row soloC⟩

theorem profile_masses (z : ℝ) (p : ChoiceProfile support) :
    selectionMass (tree z) p = ![(1 + p.val pair 0) / 3, (2 - p.val pair 0) / 3] ∧
    profileRewardMass (tree z) p = ![(2 * p.val pair 0 + z) / 3, (1 - p.val pair 0 + z) / 3] := by
  obtain ⟨hc, hb₀, hb₁, hc₀, hc₁⟩ := profile_rows p
  obtain ⟨_, _, ht, hb, hs⟩ := table z
  have sums (i : Label) : selectionMass (tree z) p i =
      (1/3) * p.val pair i + (1/3) * p.val soloB i + (1/3) * p.val soloC i := by
    rw [selectionMass_eq_sum_univ (tree z) p]
    exact sum_rows (fun ω => (1/3) * p.val ω i)
  have pay (i : Label) : profileRewardMass (tree z) p i =
      (1/3) * p.val pair i * payoff0 (tree z) {0, 1} i +
      (1/3) * p.val soloB i * payoff0 (tree z) {0} i +
      (1/3) * p.val soloC i * payoff0 (tree z) {1} i := by
    rw [profileRewardMass_eq_sum_univ (tree z) p]
    exact sum_rows (fun ω => (1/3) * p.val ω i * payoff0 (tree z) ω.val i)
  constructor <;> funext i <;> fin_cases i <;> dsimp
  · rw [sums, hb₀, hc₀]; ring
  · rw [sums, hc, hb₁, hc₁]; ring
  · rw [pay, ht, hb, hb₀, hc₀]; dsimp; ring
  · rw [pay, ht, hs, hc, hb₁, hc₁]; dsimp; ring

/-- Probability of Bordeaux conditional on the binary menu. -/
def share (β : Sensitivity) (v : Valuation Label) := Real.sigmoid (β * (v 0 - v 1))

theorem share_mem (β : Sensitivity) (v : Valuation Label) : share β v ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem share_eq_logit (β : Sensitivity) (v : Valuation Label) :
    share β v = logit β v pair.val 0 := by
  have aux (x y : ℝ) : Real.sigmoid (x - y) = Real.exp x / (Real.exp x + Real.exp y) := by
    rw [Real.sigmoid_def, neg_sub, Real.exp_sub]
    have hx := Real.exp_pos x
    have hy := Real.exp_pos y
    field_simp
  simpa [logit, logitDenom, share, pair, mul_sub] using aux (β * v 0) (β * v 1)

theorem logit_pair (β : Sensitivity) (v : Valuation Label) :
    logit β v {0, 1} = ![share β v, 1 - share β v] := by
  rw [share_eq_logit]
  funext i
  fin_cases i
  · rfl
  · exact (profile_rows (logitProfile support β v)).1

def means (z q : ℝ) : Valuation Label := ![(2 * q + z) / (1 + q), (1 - q + z) / (2 - q)]

def gap (z q : ℝ) := means z q 0 - means z q 1

theorem assessment_eq (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    assessment (tree z) β v = means z (share β v) := by
  obtain ⟨hs, hr⟩ := profile_masses z (logitProfile support β v)
  rw [share_eq_logit]
  change (fun s => profileRewardMass (tree z) (logitProfile support β v) s /
    selectionMass (tree z) (logitProfile support β v) s) = _
  rw [hr, hs]
  funext i
  fin_cases i <;> dsimp [means, logitProfile] <;> rw [div_div_div_cancel_right₀ (by norm_num : (3:ℝ) ≠ 0)]

/-- Scalar fixed point, retaining the nonnegative finite sensitivity parameter. -/
def Root (z : ℝ) (β : Sensitivity) (q : ℝ) : Prop := Real.sigmoid (β * gap z q) = q

theorem Root.mem {z q : ℝ} {β : Sensitivity} (h : Root z β q) : q ∈ Ioo (0 : ℝ) 1 :=
  (show Real.sigmoid (β * gap z q) = q from h) ▸
    show Real.sigmoid (β * gap z q) ∈ Ioo (0 : ℝ) 1 from ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem Root.share_eq {z q : ℝ} {β : Sensitivity} (h : Root z β q) : share β (means z q) = q := h

theorem Root.sve {z q : ℝ} {β : Sensitivity} (h : Root z β q) :
    IsSVE (tree z) β (means z q) := by
  rw [IsSVE, assessment_eq, h.share_eq]

theorem sve_iff (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    IsSVE (tree z) β v ↔ v = means z (share β v) := by rw [IsSVE, assessment_eq]

theorem root_of_sve {z : ℝ} {β : Sensitivity} {v : Valuation Label}
    (h : IsSVE (tree z) β v) : Root z β (share β v) :=
  congrArg (share β) ((sve_iff z β v).mp h).symm

end CQL.Wine
