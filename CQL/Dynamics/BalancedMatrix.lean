module

public import CQL.Equilibrium.BalancedBinary
public import CQL.Dynamics.LocalSpectrum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative and its skew-symmetric representative

December 24, Appendix I, physical p. 149, lines 9469–9476. Calculate
the derivative on the actual incidence table. The diagonal needs the
zero row sums, whereas each off-diagonal entry involves at most one menu.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open BinaryConstantSum Matrix Real

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {c : ℝ}

/-- The entries of Q⁻¹B, where Q is the diagonal of availability masses. -/
def weighted (T : ReducedTree S) (c : ℝ) : Matrix S S ℝ :=
  Matrix.of fun s r => (availability T s)⁻¹ * B T c s r

/-- The entries of Q⁻¹ᐟ² B Q⁻¹ᐟ². -/
def skewMatrix (T : ReducedTree S) (c : ℝ) : Matrix S S ℝ :=
  Matrix.of fun s r => (√(availability T s))⁻¹ * B T c s r * (√(availability T r))⁻¹

private theorem pair_response (h : Balanced T c) (β : Sensitivity) (s r : S) :
    let p : Valuation S := fun _ => c
    ∑ q, mass0 T {s,q} * (logit β p {s,q} s * logit β p {s,q} r *
      (c - payoff0 T {s,q} s)) = -B T c s r / 4 := by
  let p := fun _ : S => c
  have he (q : S) (hr : r ∈ ({s,q} : Finset S)) :
      mass0 T {s,q} * (logit β p {s,q} s * logit β p {s,q} r *
        (c - payoff0 T {s,q} s)) = -B T c s q / 4 := by
    by_cases hm : {s,q} ∈ T.support.menus
    · have hcard : ({s,q} : Finset S).card = 2 := h.binary ⟨{s,q},hm⟩
      simp only [p,constant_logit β c,logit_zero,ite_eq_left hr,ite_eq_left (Finset.mem_insert_self _ _),
        hcard,Nat.cast_ofNat,B]
      ring
    · simp [B,hm]
  by_cases hsr : s = r
  · subst r
    have hz : B T c s s = 0 := by linarith [h.skew s s]
    calc
      _ = ∑ q, -B T c s q / 4 :=
        Finset.sum_congr rfl fun q _ => he q (Finset.mem_insert_self _ _)
      _ = _ := by rw [← Finset.sum_div,Finset.sum_neg_distrib,h.row,hz]
  · dsimp only
    rw [Finset.sum_eq_single r]
    · exact he r (by simp)
    · intro q _ hq
      have hn : r ∉ ({s,q} : Finset S) := by simp [Ne.symm hsr,hq.symm]
      rw [logit_of_notMem _ _ hn]
      ring
    · simp

/-- The assessment derivative in the coordinate basis, including β = 0. -/
theorem assessment_partial (h : Balanced T c) (β : Sensitivity) (s r : S) :
    fderiv ℝ (assessment T β) (fun _ => c) (Pi.single r 1) s =
      (-(β : ℝ) / 2) * weighted T c s r := by
  let p := fun _ : S => c
  have hp : assessment T β p = p := (h.isSVE β).symm
  have hi := h.sum_pairs s (fun ω => logit β p ω s * logit β p ω r * (c - payoff0 T ω s))
  rw [h.pair_response β s r] at hi
  rw [assessment_partial_eq_sum,h.propensity_eq β c,hp]
  change (β : ℝ) / (availability T s / 2) *
    (∑ ω ∈ menusFor T.support s, T.parameters.mass ω * logit β p ω.val s *
      logit β p ω.val r * (c - payoff0 T ω.val s)) = _
  simp only [mul_assoc] at hi ⊢
  rw [← hi,weighted,of_apply]
  have hs := (availability_pos T s).ne'
  field_simp
  ring

theorem normalized_matrix (h : Balanced T c) (β : Sensitivity) :
    LinearMap.toMatrix' (normalizedJacobian T β (fun _ => c)) =
      (-(β : ℝ) / 2) • weighted T c - 1 := by
  ext s r
  change fderiv ℝ (assessment T β) (fun _ => c) (Pi.single r 1) s -
    (Pi.single r 1 : Valuation S) s = _
  rw [h.assessment_partial,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Pi.single_apply]
  rfl

/-- Similarity by the invertible diagonal of square roots, and the skew
identity for the resulting representative. -/
theorem similarity (h : Balanced T c) :
    let D := diagonal (fun s => √(availability T s))
    D.det ≠ 0 ∧ D * weighted T c = skewMatrix T c * D ∧
      ∀ s r, skewMatrix T c r s = -skewMatrix T c s r := by
  have hp (s : S) := (sqrt_pos.mpr (availability_pos T s)).ne'
  refine ⟨?_,?_,?_⟩
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => hp s
  · ext s r
    rw [diagonal_mul,mul_diagonal,weighted,skewMatrix,of_apply,of_apply]
    have hs := (availability_pos T s).ne'
    have hss := hp s
    have hrr := hp r
    field_simp
    rw [sq_sqrt (availability_pos T s).le]
  · intro s r
    rw [skewMatrix,of_apply,of_apply,h.skew s r]
    ring

end CQL.Balanced
