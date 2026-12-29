module

public import CQL.Core.Equilibrium
public import CQL.Core.ParameterSpace
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cyclic three-menu example

Appendix Lemma B.2, `app:eq:VEcontinuum`, lines 935–983 (physical PDF p. 59),
and article line 536, footnote 16 (p. 15). The classes `0, 1, 2` are A, B, C.
The row indexed by `i` pays one to `i` and zero to its cyclic successor.
-/

@[expose] public section

noncomputable section

namespace CQL.CyclicTriangle

open Filter Set
open scoped BigOperators Topology

/-- The primitive specification in B.2, expressed in the shared zero-extended coordinates. -/
def Symmetric (T : ReducedTree (Fin 3)) : Prop :=
  T.support.menus = {{0, 1}, {1, 2}, {2, 0}} ∧ ∀ i : Fin 3,
    mass0 T {i, i + 1} = 1 / 3 ∧ payoff0 T {i, i + 1} i = 1 ∧
      payoff0 T {i, i + 1} (i + 1) = 0

/-- One feasible, interior profile supports the common valuation `t` in all three classes. -/
def FullyMixedDiagonalVE (T : ReducedTree (Fin 3)) (t : ℝ) : Prop :=
  ∃ q : ChoiceProfile T.support, IsVE T (fun _ => t) q ∧
    ∀ (ω : Menu T.support) (s : Fin 3), s ∈ ω.val → 0 < q.val ω s

private abbrev next (i : Fin 3) := i + 1
private abbrev prev (i : Fin 3) := i + 2
private abbrev edge (i : Fin 3) : Finset (Fin 3) := {i, next i}

private theorem next_ne (i : Fin 3) : next i ≠ i := by revert i; decide
private theorem next_prev (i : Fin 3) : next (prev i) = i := by revert i; decide
private theorem prev_next (i : Fin 3) : prev (next i) = i := by revert i; decide
private theorem next_next (i : Fin 3) : next (next i) = prev i := by revert i; decide
private theorem prev_prev (i : Fin 3) : prev (prev i) = next i := by revert i; decide

/-- Precisely the supported menus `{A,B}`, `{B,C}`, `{C,A}`. -/
def support : MenuSupport (Fin 3) where
  menus := {{0, 1}, {1, 2}, {2, 0}}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

private def row (i : Fin 3) : Menu support := ⟨edge i, by revert i; decide⟩

/-- The first-listed class of each supported row. -/
def rowIndex (ω : Menu support) : Fin 3 :=
  if ω.val = {0, 1} then 0 else if ω.val = {1, 2} then 1 else 2

private def rows : Fin 3 ≃ Menu support where
  toFun := row
  invFun := rowIndex
  left_inv := by decide
  right_inv := by decide

private theorem rowIndex_row (i : Fin 3) : rowIndex (row i) = i := rows.left_inv i

private def firstPay (θ : Parameters support) (i : Fin 3) : ℝ :=
  θ.payoff ⟨row i, ⟨i, Finset.mem_insert_self _ _⟩⟩

private def secondPay (θ : Parameters support) (i : Fin 3) : ℝ :=
  θ.payoff ⟨row i, ⟨next i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

/-- Equal menu masses, with payoffs `(1,0)` in the indicated cyclic order. -/
def symmetricParameters : Parameters support where
  mass := fun _ => 1 / 3
  mass_pos := fun _ => by norm_num
  sum_mass := by rw [← rows.sum_comp]; norm_num
  payoff := fun j => if j.2.val = rowIndex j.1 then 1 else 0

/-- The reduced decision tree at the symmetric primitives in B.2. -/
def tree : ReducedTree (Fin 3) := ⟨support, symmetricParameters⟩

private theorem symmetric_first (i : Fin 3) : firstPay symmetricParameters i = 1 := by
  simp [firstPay, symmetricParameters, rowIndex_row]

private theorem symmetric_second (i : Fin 3) : secondPay symmetricParameters i = 0 := by
  simp [secondPay, symmetricParameters, rowIndex_row]

private theorem first_eq (θ : Parameters support) (i : Fin 3) :
    payoff0 ⟨support, θ⟩ (edge i) i = firstPay θ i :=
  payoff0_of_mem _ (row i).property (Finset.mem_insert_self _ _)

private theorem second_eq (θ : Parameters support) (i : Fin 3) :
    payoff0 ⟨support, θ⟩ (edge i) (next i) = secondPay θ i :=
  payoff0_of_mem _ (row i).property (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem mass_eq (θ : Parameters support) (i : Fin 3) :
    mass0 ⟨support, θ⟩ (edge i) = θ.mass (row i) := mass0_of_mem _ (row i).property

/-- The primitive specification is realized by an actual reduced tree. -/
theorem tree_symmetric : Symmetric tree := by
  refine ⟨rfl, fun i => ⟨mass_eq symmetricParameters i, ?_, ?_⟩⟩
  · exact (first_eq symmetricParameters i).trans (symmetric_first i)
  · exact (second_eq symmetricParameters i).trans (symmetric_second i)

/-- The support and six available payoffs determine this labeled tree uniquely. -/
theorem eq_tree_of_symmetric {T : ReducedTree (Fin 3)} (h : Symmetric T) : T = tree := by
  obtain ⟨H, θ⟩ := T
  have hH : H = support := by
    obtain ⟨_, _, _, _⟩ := H
    congr 1
    exact h.1
  subst H
  have hθ : θ = symmetricParameters := by
    apply (parametersEquivProd support).injective
    apply Prod.ext
    · apply Subtype.ext
      funext ω
      obtain ⟨i, rfl⟩ := rows.surjective ω
      exact (mass_eq θ i).symm.trans (h.2 i).1
    · funext j
      obtain ⟨ω, s, hs⟩ := j
      obtain ⟨i, rfl⟩ := rows.surjective ω
      change s ∈ edge i at hs
      rcases Finset.mem_insert.mp hs with he | hs
      · subst s
        exact ((first_eq θ i).symm.trans (h.2 i).2.1).trans (symmetric_first i).symm
      · obtain rfl := Finset.mem_singleton.mp hs
        exact ((second_eq θ i).symm.trans (h.2 i).2.2).trans (symmetric_second i).symm
  exact congrArg (ReducedTree.mk support) hθ

private theorem sum_incident (s : Fin 3) (f : Menu support → ℝ) :
    ∑ ω ∈ menusFor support s, f ω = f (row s) + f (row (prev s)) := by
  have h : menusFor support s = {row s, row (prev s)} := by revert s; decide
  have hne : row s ≠ row (prev s) := by revert s; decide
  rw [h, Finset.sum_pair hne]

private theorem selection_eq (θ : Parameters support) (q : ChoiceProfile support) (i : Fin 3) :
    selectionMass ⟨support, θ⟩ q i = θ.mass (row i) * q.val (row i) i +
      θ.mass (row (prev i)) * q.val (row (prev i)) i := sum_incident i _

private theorem reward_eq (θ : Parameters support) (q : ChoiceProfile support) (i : Fin 3) :
    profileRewardMass ⟨support, θ⟩ q i = θ.mass (row i) * q.val (row i) i * firstPay θ i +
      θ.mass (row (prev i)) * q.val (row (prev i)) i * secondPay θ (prev i) := by
  unfold profileRewardMass
  change (∑ ω ∈ menusFor support i, _) = _
  rw [sum_incident]
  change _ * payoff0 ⟨support, θ⟩ (edge i) i + _ * payoff0 ⟨support, θ⟩ (edge (prev i)) i = _
  rw [first_eq, show payoff0 ⟨support, θ⟩ (edge (prev i)) i = secondPay θ (prev i) from
    (congrArg (payoff0 ⟨support, θ⟩ (edge (prev i))) (next_prev i)).symm.trans (second_eq θ (prev i))]

private def mix (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Ioo 0 1) : ChoiceProfile support :=
  ⟨fun ω s => if s = rowIndex ω then x (rowIndex ω) else
      if s = next (rowIndex ω) then 1 - x (rowIndex ω) else 0, by
    intro ω
    obtain ⟨i, rfl⟩ := rows.surjective ω
    change (∀ s : Fin 3, 0 ≤ if s = rowIndex (row i) then _ else _) ∧ _
    simp only [show ∀ j, rows j = row j from fun _ => rfl, rowIndex_row]
    refine ⟨fun s => ?_, fun s hs => ?_, ?_⟩
    · split_ifs <;> first | exact (hx i).1.le | exact sub_nonneg.mpr (hx i).2.le | exact le_rfl
    · change s ∉ edge i at hs
      simp only [edge, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp [hs.1, hs.2]
    · change (∑ s ∈ edge i, _) = 1
      rw [Finset.sum_pair (next_ne i).symm]
      simp⟩

private theorem mix_first (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Ioo 0 1) (i : Fin 3) :
    (mix x hx).val (row i) i = x i := by simp [mix, rowIndex_row]

private theorem mix_second (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Ioo 0 1) (i : Fin 3) :
    (mix x hx).val (row i) (next i) = 1 - x i := by simp [mix, rowIndex_row]

private theorem mix_interior (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Ioo 0 1)
    (ω : Menu support) (s : Fin 3) (hs : s ∈ ω.val) : 0 < (mix x hx).val ω s := by
  obtain ⟨i, rfl⟩ := rows.surjective ω
  change s ∈ edge i at hs
  rcases Finset.mem_insert.mp hs with he | hs
  · subst s
    exact (mix_first x hx i).symm ▸ (hx i).1
  · obtain rfl := Finset.mem_singleton.mp hs
    exact (mix_second x hx i).symm ▸ sub_pos.mpr (hx i).2

private theorem fullyMixed_of_balance (θ : Parameters support) (t : ℝ)
    (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Ioo 0 1)
    (h : ∀ i, θ.mass (row i) * (firstPay θ i - t) * x i +
      θ.mass (row (prev i)) * (t - secondPay θ (prev i)) * x (prev i) =
      θ.mass (row (prev i)) * (t - secondPay θ (prev i))) :
    FullyMixedDiagonalVE ⟨support, θ⟩ t := by
  refine ⟨mix x hx, ⟨?_, ?_⟩, mix_interior x hx⟩
  · intro ω s hs
    exact ⟨by_contra fun hn => hs.ne' ((mix x hx).of_notMem ω hn), fun _ _ => le_rfl⟩
  · intro i
    rw [selection_eq, reward_eq, mix_first]
    have hp : (mix x hx).val (row (prev i)) i = 1 - x (prev i) := by
      simpa only [next_prev] using mix_second x hx (prev i)
    rw [hp]
    linarith only [h i]

/-- B.2.p1. Each common valuation strictly between zero and one has a fully mixed VE. -/
theorem fullyMixedDiagonalVE_of_symmetric {T : ReducedTree (Fin 3)} (hT : Symmetric T)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : FullyMixedDiagonalVE T t := by
  rw [eq_tree_of_symmetric hT]
  apply fullyMixed_of_balance symmetricParameters t (fun _ => t) (fun _ => ht)
  intro i
  rw [symmetric_first, symmetric_second]
  change 1 / 3 * (1 - t) * t + 1 / 3 * (t - 0) * t = 1 / 3 * (t - 0)
  ring

private abbrev score (β : Sensitivity) (v : Valuation (Fin 3)) (i : Fin 3) : ℝ :=
  Real.exp ((β : ℝ) * v i)

private theorem binary_logit (β : Sensitivity) (v : Valuation (Fin 3)) (i s : Fin 3)
    (hs : s ∈ edge i) : logit β v (edge i) s = score β v s / (score β v i + score β v (next i)) := by
  rw [logit_of_mem _ _ hs, logitDenom, Finset.sum_pair (next_ne i).symm]

private theorem binary_assessment (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (1 / 3 * (x / (x + y))) / (1 / 3 * (x / (x + y)) + 1 / 3 * (x / (z + x))) =
      (z + x) / (2 * x + y + z) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  field_simp
  ring

private theorem assessment_formula (β : Sensitivity) (v : Valuation (Fin 3)) (i : Fin 3) :
    assessment tree β v i = (score β v (prev i) + score β v i) /
      (2 * score β v i + score β v (next i) + score β v (prev i)) := by
  change profileRewardMass ⟨support, symmetricParameters⟩ (logitProfile support β v) i /
    selectionMass ⟨support, symmetricParameters⟩ (logitProfile support β v) i = _
  rw [reward_eq, selection_eq, symmetric_first, symmetric_second, mul_zero, add_zero, mul_one]
  change (1 / 3 * logit β v (edge i) i) /
    (1 / 3 * logit β v (edge i) i + 1 / 3 * logit β v (edge (prev i)) i) = _
  have hp : i ∈ edge (prev i) := by simp [edge, next_prev]
  rw [binary_logit _ _ _ _ (Finset.mem_insert_self _ _), binary_logit _ _ _ _ hp, next_prev]
  exact binary_assessment _ _ _ (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)

private theorem isSVE_iff_half (β : Sensitivity) (v : Valuation (Fin 3)) :
    IsSVE tree β v ↔ v = fun _ => (1 / 2 : ℝ) := by
  have hden (u : Valuation (Fin 3)) (i : Fin 3) :
      0 < 2 * score β u i + score β u (next i) + score β u (prev i) := by positivity
  constructor
  · intro hv
    have hmono {i j : Fin 3} (h : v i ≤ v j) : score β v i ≤ score β v j :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h β.property)
    have low (i : Fin 3) (h : v (next i) ≤ v (prev i)) : (1 / 2 : ℝ) ≤ v i := by
      rw [congrFun hv i, assessment_formula, le_div_iff₀ (hden v i)]
      linarith only [hmono h]
    have high (i : Fin 3) (h : v (prev i) ≤ v (next i)) : v i ≤ (1 / 2 : ℝ) := by
      rw [congrFun hv i, assessment_formula, div_le_iff₀ (hden v i)]
      linarith only [hmono h]
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) v Finset.univ_nonempty
    have hm (j : Fin 3) : v j ≤ v i := hmax j (Finset.mem_univ _)
    have hn := low (next i) (by simpa only [prev_next, next_next] using hm (prev i))
    have hp := high (prev i) (by simpa only [next_prev, prev_prev] using hm (next i))
    have hi := high i (hp.trans hn)
    have hp' := low (prev i) (by simpa only [next_prev, prev_prev] using hi.trans hn)
    funext j
    have hcases : ∀ i j : Fin 3, j = i ∨ j = next i ∨ j = prev i := by decide
    rcases hcases i j with rfl | rfl | rfl
    · exact le_antisymm hi (hn.trans (hm _))
    · exact le_antisymm ((hm _).trans hi) hn
    · exact le_antisymm hp hp'
  · rintro rfl
    funext i
    rw [assessment_formula, eq_div_iff (hden _ i).ne']
    dsimp only [score]
    ring

/-- B.2.p3. The same unique symmetric fixed point applies to every finite sensitivity, including zero. -/
theorem sveSet_of_symmetric {T : ReducedTree (Fin 3)} (hT : Symmetric T) (β : Sensitivity) :
    sveSet T β = {fun _ => (1 / 2 : ℝ)} := by
  rw [eq_tree_of_symmetric hT]
  exact Set.ext (isSVE_iff_half β)

/-- B.2.p4. Diverging sensitivities attain the constant half-vector and force every limit to equal it. -/
theorem lsveSet_of_symmetric {T : ReducedTree (Fin 3)} (hT : Symmetric T) :
    lsveSet T = {fun _ => (1 / 2 : ℝ)} := by
  rw [eq_tree_of_symmetric hT]
  ext v
  change IsLSVE tree v ↔ v = fun _ => (1 / 2 : ℝ)
  constructor
  · rintro ⟨b, u, _, hu, hlim⟩
    exact tendsto_nhds_unique_of_forall hlim tendsto_const_nhds fun n =>
      (isSVE_iff_half (b n) (u n)).1 (hu n)
  · rintro rfl
    exact ⟨fun n => (n : Sensitivity), fun _ _ => 1 / 2, tendsto_natCast_atTop_atTop,
      fun n => (isSVE_iff_half _ _).2 rfl, tendsto_const_nhds⟩

/-! The balance equations are linear in the three first-label probabilities. We solve them
in the full parameter space and use continuity at the symmetric primitives to keep all six
available choice probabilities positive on a product neighborhood. -/

private abbrev Inputs := ℝ × Parameters support

private def winCoeff (z : Inputs) (i : Fin 3) : ℝ :=
  z.2.mass (row i) * (firstPay z.2 i - z.1)

private def loseCoeff (z : Inputs) (i : Fin 3) : ℝ :=
  z.2.mass (row i) * (z.1 - secondPay z.2 i)

private def determinant (a c : Fin 3 → ℝ) : ℝ :=
  a 0 * a 1 * a 2 + c 0 * c 1 * c 2

private def numerator (a c : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  c (prev i) * (a (prev i) * a (next i) - c (next i) * a (next i) + c (next i) * c i)

private def solution (z : Inputs) (i : Fin 3) : ℝ :=
  numerator (winCoeff z) (loseCoeff z) i / determinant (winCoeff z) (loseCoeff z)

private theorem solution_balance (z : Inputs)
    (hd : determinant (winCoeff z) (loseCoeff z) ≠ 0) (i : Fin 3) :
    winCoeff z i * solution z i + loseCoeff z (prev i) * solution z (prev i) =
      loseCoeff z (prev i) := by
  unfold solution
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
  fin_cases i <;> norm_num [numerator, determinant, prev, next] <;> ring

private theorem winCoeff_symmetric (t : ℝ) (i : Fin 3) :
    winCoeff (t, symmetricParameters) i = 1 / 3 * (1 - t) := by
  change 1 / 3 * (firstPay symmetricParameters i - t) = _
  rw [symmetric_first]

private theorem loseCoeff_symmetric (t : ℝ) (i : Fin 3) :
    loseCoeff (t, symmetricParameters) i = 1 / 3 * t := by
  change 1 / 3 * (t - secondPay symmetricParameters i) = _
  rw [symmetric_second, sub_zero]

private theorem determinant_symmetric (t : ℝ) :
    determinant (winCoeff (t, symmetricParameters)) (loseCoeff (t, symmetricParameters)) =
      ((1 - t) ^ 3 + t ^ 3) / 27 := by
  simp only [determinant, winCoeff_symmetric, loseCoeff_symmetric]
  ring

private theorem determinant_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < determinant (winCoeff (t, symmetricParameters)) (loseCoeff (t, symmetricParameters)) := by
  rw [determinant_symmetric]
  have h₁ := ht.1
  have h₂ := sub_pos.mpr ht.2
  positivity

private theorem solution_symmetric {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    solution (t, symmetricParameters) i = t := by
  apply (div_eq_iff (determinant_pos ht).ne').2
  simp only [numerator, determinant_symmetric, winCoeff_symmetric, loseCoeff_symmetric]
  ring

private theorem continuous_mass (i : Fin 3) : Continuous (fun z : Inputs => z.2.mass (row i)) :=
  (continuous_apply (row i)).comp (continuous_subtype_val.comp
    ((parametersHomeomorphProd support).continuous.fst.comp continuous_snd))

private theorem continuous_pay (j : Incidence support) : Continuous (fun z : Inputs => z.2.payoff j) :=
  (continuous_apply j).comp ((parametersHomeomorphProd support).continuous.snd.comp continuous_snd)

private theorem continuous_winCoeff (i : Fin 3) : Continuous (fun z => winCoeff z i) :=
  (continuous_mass i).mul ((continuous_pay _).sub continuous_fst)

private theorem continuous_loseCoeff (i : Fin 3) : Continuous (fun z => loseCoeff z i) :=
  (continuous_mass i).mul (continuous_fst.sub (continuous_pay _))

private theorem continuous_determinant :
    Continuous (fun z => determinant (winCoeff z) (loseCoeff z)) :=
  (((continuous_winCoeff 0).mul (continuous_winCoeff 1)).mul (continuous_winCoeff 2)).add
    (((continuous_loseCoeff 0).mul (continuous_loseCoeff 1)).mul (continuous_loseCoeff 2))

private theorem continuous_numerator (i : Fin 3) :
    Continuous (fun z => numerator (winCoeff z) (loseCoeff z) i) :=
  (continuous_loseCoeff (prev i)).mul ((((continuous_winCoeff (prev i)).mul
    (continuous_winCoeff (next i))).sub ((continuous_loseCoeff (next i)).mul
    (continuous_winCoeff (next i)))).add ((continuous_loseCoeff (next i)).mul (continuous_loseCoeff i)))

/-- B.2.p2. An open neighborhood in the entire fixed-support parameter space and an open interval
around any prescribed interior `t₀` work simultaneously for all their primitives and valuations. -/
theorem robust_fullyMixedDiagonalVE {T : ReducedTree (Fin 3)} (hT : Symmetric T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ l r : ℝ, t₀ ∈ Ioo l r ∧ Ioo l r ⊆ Ioo (0 : ℝ) 1 ∧
      ∃ U : Set (Parameters T.support), IsOpen U ∧ T.parameters ∈ U ∧
        ∀ θ ∈ U, ∀ t ∈ Ioo l r, FullyMixedDiagonalVE ⟨T.support, θ⟩ t := by
  obtain rfl := eq_tree_of_symmetric hT
  let valid : Set Inputs := {z | 0 < determinant (winCoeff z) (loseCoeff z) ∧
    ∀ i, solution z i ∈ Ioo 0 1}
  have hd := determinant_pos ht₀
  have hin (i : Fin 3) : ∀ᶠ z in 𝓝 (t₀, symmetricParameters), solution z i ∈ Ioo 0 1 := by
    have hc : ContinuousAt (fun z => solution z i) (t₀, symmetricParameters) :=
      (continuous_numerator i).continuousAt.div continuous_determinant.continuousAt hd.ne'
    apply hc.tendsto (isOpen_Ioo.mem_nhds _)
    simpa only [solution_symmetric ht₀] using ht₀
  have hv : valid ∈ 𝓝 (t₀, symmetricParameters) :=
    Filter.Eventually.and (continuous_determinant.continuousAt.tendsto (isOpen_Ioi.mem_nhds hd))
      (eventually_all.mpr hin)
  obtain ⟨V, U, hV, htV, hU, hθU, hprod⟩ := mem_nhds_prod_iff'.mp hv
  obtain ⟨l, r, htI, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (hV.mem_nhds htV) (isOpen_Ioo.mem_nhds ht₀))
  refine ⟨l, r, htI, fun _ ht => (hI ht).2, U, hU, hθU, fun θ hθ t ht => ?_⟩
  obtain ⟨hd', hx⟩ := hprod (show (t, θ) ∈ V ×ˢ U from ⟨(hI ht).1, hθ⟩)
  exact fullyMixed_of_balance θ t (solution (t, θ)) hx (solution_balance (t, θ) hd'.ne')

end CQL.CyclicTriangle
