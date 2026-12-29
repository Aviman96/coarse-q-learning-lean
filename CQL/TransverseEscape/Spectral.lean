module

public import CQL.ExpandingVariation.Projector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Adapted inner products for the spectral splitting

December 24, Appendix A, lines 2572–2582 and 2592–2595.
Construct the required inner products directly from the annihilating
polynomials of the two invariant subspaces. Each linear factor updates a
complex observation. The sum of the real inner products of its successive
values controls the off-diagonal terms. Summing over an entire dual basis
makes the form positive definite. Repeated roots are retained and center
blocks need not be semisimple.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Polynomial Isolation ExpandingVariation
open scoped RealInnerProductSpace

open scoped ComplexConjugate

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Symmetry and first-coordinate linearity. Positivity is proved after summation. -/
structure Form (Q : E → E → ℝ) : Prop where
  symm : ∀ x y, Q y x = Q x y
  add : ∀ x y z, Q (x+y) z = Q x z + Q y z
  scale : ∀ x y r, Q (r • x) y = r * Q x y

theorem coordinates [FiniteDimensional ℝ E] (Q : E → E → ℝ) (hf : Form Q)
    (hp : ∀ x, 0 ≤ Q x x) (hd : ∀ x, Q x x = 0 → x = 0) :
    ∃ U : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∀ x y, ⟪U x, U y⟫ = Q x y := by
  let cd : InnerProductSpace.Core ℝ E := {
    inner := Q
    conj_inner_symm := fun x y => hf.symm x y
    re_inner_nonneg := hp
    add_left := hf.add
    smul_left := hf.scale
    definite := hd }
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore cd.toCore
  let e := (stdOrthonormalBasis ℝ E).repr
  exact ⟨e.toLinearEquiv, fun x y => e.inner_map_map x y⟩
end Algebra

theorem complex_diagonal (z x : ℂ) : ⟪x, z*x⟫ = z.re * ‖x‖^2 := by
  change ⟪x, z • x⟫ = _
  rw [real_inner_eq_re_inner ℂ, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem cross (x y : ℂ) {b : ℝ} (hb : |b| ≤ 1) :
    -(‖x‖^2+‖y‖^2) ≤ 2*b*⟪x, y⟫ := by
  have ha : |b * ⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (abs_real_inner_le_norm x y)
  nlinarith only [(abs_le.mp ha).1, sq_nonneg (‖x‖ - ‖y‖)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Remove one linear factor per step. The extra term on the left
absorbs the cross term involving the next observation in the induction. -/
theorem observation_form (A : Module.End ℝ E) {d b r : ℝ} (hd : 0 < d) (hb : |b| ≤ 1)
    (s : Multiset ℂ) (hs : ∀ z ∈ s, r ≤ b * z.re) (L : Obs E)
    (ha : aeval (pull A) (factors s) L = 0) :
    ∃ Q : E → E → ℝ, Form Q ∧ (∀ x, ‖L x‖^2 ≤ Q x x) ∧
      ∀ x, (r-d)*Q x x + d/2*‖L x‖^2 ≤ b * Q x (A x) := by
  induction s using Multiset.induction_on generalizing L with
  | empty =>
    have hz : L = 0 := by simpa [factors] using ha
    subst L
    exact ⟨fun _ _ => 0, ⟨by simp, by simp, by simp⟩, by simp, by simp⟩
  | cons z s ih =>
    -- L(Ax) = z L(x) + d K(x). The remaining polynomial kills K.
    let K : Obs E := (d : ℂ)⁻¹ • (pull A L - z • L)
    have hk : aeval (pull A) (factors s) K = 0 := by
      unfold K
      rw [map_smul, remove_factor A L z s ha]
      apply ContinuousLinearMap.ext
      intro x
      exact mul_zero ((d : ℂ)⁻¹)
    obtain ⟨Q, hf, hq, h⟩ := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)) K hk
    refine ⟨fun x y => ⟪L x, L y⟫ + Q x y, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x y
      rw [real_inner_comm, hf.symm x y]
    · intro x y z
      rw [map_add, inner_add_left, hf.add]
      ring
    · intro x y a
      rw [map_smul, real_inner_smul_left, hf.scale, mul_add]
    · intro x
      dsimp only
      rw [real_inner_self_eq_norm_sq (L x)]
      exact le_add_of_nonneg_right ((sq_nonneg _).trans (hq x))
    intro x
    have he : L (A x) = z * L x + d • (K x) := by
      have hh : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      rw [Complex.real_smul]
      change _ = _ + (d : ℂ) * ((d : ℂ)⁻¹ * (L (A x) - z * L x))
      rw [mul_inv_cancel_left₀ hh, add_sub_cancel]
    dsimp only
    rw [real_inner_self_eq_norm_sq (L x), he, inner_add_right, complex_diagonal, real_inner_smul_right]
    linarith only [h x, mul_le_mul_of_nonneg_right (hs z (Multiset.mem_cons_self ..))
      (sq_nonneg ‖L x‖), mul_le_mul_of_nonneg_left (cross (L x) (K x) hb) hd.le]

abbrev Orthogonal (X : Type*) [AddCommGroup X] [Module ℝ X] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ X))

/-- Summing the observation estimates over the coordinates of a
basis yields a positive definite form even for a nonnormal operator. -/
theorem adapted (A : Module.End ℝ E) {d b r : ℝ} (hd : 0 < d) (hb : |b| ≤ 1)
    (s : Multiset ℂ) (hs : ∀ z ∈ s, r ≤ b * z.re)
    (ha : aeval (pull A) (factors s) = 0) :
    ∃ U : E ≃L[ℝ] Orthogonal E,
      ∀ x, (r-d)*‖U x‖^2 ≤ b * ⟪U x, U (A x)⟫ := by
  let e := Module.finBasis ℝ E
  let L : Fin (Module.finrank ℝ E) → Obs E :=
    fun i => Complex.ofRealCLM.comp (e.coord i).toContinuousLinearMap
  have h (i) := observation_form A hd hb s hs (L i) (by rw [ha]; rfl)
  choose q hq hnorm hineq using h
  let Q : E → E → ℝ := fun x y => ∑ i, q i x y
  have hf : Form Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      exact Finset.sum_congr rfl fun i _ => (hq i).symm x y
    · intro x y z
      unfold Q
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hq i).add x y z
    · intro x y a
      unfold Q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (hq i).scale x y a
  have hn (x : E) (i) : 0 ≤ q i x x := (sq_nonneg _).trans (hnorm i x)
  have hz (x : E) (hx : Q x x = 0) : x = 0 := by
    apply e.ext_elem
    intro i
    have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn x j)).mp hx i (Finset.mem_univ _)
    have hl := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm ((hnorm i x).trans hu.le) (sq_nonneg _)))
    change ((e.repr x i : ℝ) : ℂ) = 0 at hl
    simpa using Complex.ofReal_eq_zero.mp hl
  obtain ⟨U, hU⟩ := coordinates Q hf (fun x => Finset.sum_nonneg fun i _ => hn x i) hz
  refine ⟨U.toContinuousLinearEquiv, fun x => ?_⟩
  change (r-d)*‖U x‖^2 ≤ b * ⟪U x, U (A x)⟫
  rw [← real_inner_self_eq_norm_sq, hU, hU]
  unfold Q
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg ‖L i x‖))).trans
    (hineq i x)

theorem adapted_real (A : Module.End ℝ E) {d b r : ℝ} (hd : 0 < d) (hb : |b| ≤ 1)
    (s : Multiset ℂ) (hs : ∀ z ∈ s, r ≤ b * z.re)
    (ha : aeval A (realFactors s) = 0) :
    ∃ U : E ≃L[ℝ] Orthogonal E,
      ∀ x, (r-d)*‖U x‖^2 ≤ b * ⟪U x, U (A x)⟫ := by
  apply adapted A hd hb (s + s.map conj)
  · intro z hz
    rcases Multiset.mem_add.mp hz with h|h
    · exact hs z h
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp h
    rw [Complex.conj_re]
    exact hs w hw
  have he : factors (s + s.map conj) = (realFactors s).map (algebraMap ℝ ℂ) := by
    rw [complex_factors]
    simp [factors]
  rw [he, aeval_map_algebraMap]
  apply LinearMap.ext
  intro L
  apply ContinuousLinearMap.ext
  intro x
  rw [pull_poly, ha, LinearMap.zero_apply, map_zero]
  rfl

def onKernel (A : Module.End ℝ E) (p : ℝ[X]) :
    Module.End ℝ (LinearMap.ker (aeval A p)) :=
  A.restrict fun _ h => invariant A h

omit [FiniteDimensional ℝ E] in
theorem onKernel_pow (A : Module.End ℝ E) (p : ℝ[X]) (n : ℕ)
    (x : LinearMap.ker (aeval A p)) :
    (((onKernel A p)^n) x : E) = (A^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg A ih

omit [FiniteDimensional ℝ E] in
theorem onKernel_poly (A : Module.End ℝ E) (p q : ℝ[X])
    (x : LinearMap.ker (aeval A p)) :
    (aeval (onKernel A p) q x : E) = (aeval A q) x := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hq, hr]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def]
    change c • (((onKernel A p)^n) x : E) = c • ((A^n) x)
    rw [onKernel_pow]

omit [FiniteDimensional ℝ E] in
theorem annihilates (A : Module.End ℝ E) (p : ℝ[X]) :
    aeval (onKernel A p) p = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (onKernel_poly A p p x).trans (LinearMap.mem_ker.mp x.property)

theorem gap (s : Multiset ℂ) (hs : ∀ z ∈ s, 0 < z.re) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, 8*d ≤ z.re := by
  classical
  by_cases hn : s.toFinset.Nonempty
  · obtain ⟨z, hz, h⟩ := Finset.exists_min_image s.toFinset Complex.re hn
    have hz' := hs z (Multiset.mem_toFinset.mp hz)
    refine ⟨z.re/8, by positivity, fun w hw => ?_⟩
    linarith only [h w (Multiset.mem_toFinset.mpr hw)]
  · exact ⟨1, one_pos, fun x hx => (hn ⟨x, Multiset.mem_toFinset.mpr hx⟩).elim⟩

abbrev fast (A : Module.End ℝ E) : Module.End ℝ (plus A) :=
  onKernel A (positive A.charpoly)

abbrev slow (A : Module.End ℝ E) : Module.End ℝ (nonpositive A) :=
  onKernel A (remaining A.charpoly)

/-- Choose a common gap parameter. On the complement use the negative
sign in the observation estimate, allowing real parts equal to zero. -/
theorem pair_coords (A : Module.End ℝ E) :
    ∃ d : ℝ, 0 < d ∧
    ∃ U : plus A ≃L[ℝ] Orthogonal (plus A),
    ∃ Z : nonpositive A ≃L[ℝ] Orthogonal (nonpositive A),
      (∀ x, 7*d*‖U x‖^2 ≤ ⟪U x, U (fast A x)⟫) ∧
      (∀ x, ⟪Z x, Z (slow A x)⟫ ≤ d*‖Z x‖^2) := by
  let s := (A.charpoly.aroots ℂ).filter (fun z => 0 < z.re)
  let t := (A.charpoly.aroots ℂ).filter (fun z => ¬0 < z.re)
  obtain ⟨d, hd, h⟩ := gap s (fun _ hz => (Multiset.mem_filter.mp hz).2)
  have hs : ∀ z ∈ s, 8*d ≤ 1 * z.re := by simpa only [one_mul] using h
  have ht : ∀ z ∈ t, 0 ≤ (-1 : ℝ) * z.re := by
    intro z hz
    simpa using not_lt.mp (Multiset.mem_filter.mp hz).2
  obtain ⟨U, hU⟩ := adapted_real (fast A) hd (by norm_num : |(1 : ℝ)| ≤ 1) s hs
    (annihilates A (positive A.charpoly))
  obtain ⟨Z, hZ⟩ := adapted_real (slow A) hd (by norm_num : |(-1 : ℝ)| ≤ 1) t ht
    (annihilates A (remaining A.charpoly))
  exact ⟨d, hd, U, Z, fun x => by linarith only [hU x], fun x => by linarith only [hZ x]⟩

end CQL.TransverseEscape
