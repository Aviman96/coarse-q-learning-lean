module

public import CQL.OrbitWelfare.Physical
public import CQL.Probability.HarmonicInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relating prior-adjusted shares and actual observations

Subtracting observed choices of A from all AB dates counts exactly
the AB choices of B. Subtracting choices of C from all BC and singleton
C dates counts exactly the BC choices of B.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CQL.Cycling.Robust.Record
open Probability

universe a i w
variable {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {Ω : Type w} (D : ObjectiveModel A I) (e : D.ActiveClass ≃ Classes)
  (X : Draws Ω A I) (x : Ω)

def rate (m : Finset Classes) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, seen D e m (X.menu k x)) / n

def empirical (s : D.ActiveClass) (n : ℕ) : ℝ :=
  (visitsBefore (fun j => X.choice j x) n s.val : ℝ) / n

theorem prior_error (κ : Prior I) (s : D.ActiveClass)
    (hx : ∀ j, X.choice j x ∈ D.activeLabels) :
    Tendsto (fun n => empirical D X x s n - retainedFrequency D κ X n x s)
      atTop (𝓝 0) := by
  let χ := priorMass (retainedPrior D κ)
  have hn : Nonempty D.ActiveClass := ⟨s⟩
  have hp : 0 < χ := priorMass_pos _
  have hv := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop χ
  have hs : Tendsto (fun n : ℕ => χ / (n:ℝ) * retainedFrequency D κ X n x s)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hv
    · exact mul_nonneg (div_nonneg hp.le (Nat.cast_nonneg _))
        ((retainedFrequency_mem_simplex hx n).1 s).le
    · have h := retainedFrequency_mem_simplex (D := D) (κ := κ) hx n
      have he := Finset.single_le_sum (f := retainedFrequency D κ X n x)
        (fun j _ => (h.1 j).le) (Finset.mem_univ s)
      rw [h.2] at he
      exact mul_le_of_le_one_right (div_nonneg hp.le (Nat.cast_nonneg _)) he
  have ht := hs.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (κ.val s.val))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn'
  have hd : 0 < χ + n := add_pos hp hn₀
  unfold empirical retainedFrequency
  change χ / (n:ℝ) * ((_ + _) / (χ + n)) - _ = _ - ((_ + _) / (χ + n))
  field_simp
  ring

variable {D e X x} {θ : Θ}

theorem frequencies (rel : TableRelabel D.reducedTree θ.tree e)
    (hp : ∀ j, 0 < D.mass (X.menu j x)) (hx : ∀ j, X.choice j x ∈ D.activeLabels)
    (ha : ∀ j, X.arm j x ∈ representatives D.classOf (X.menu j x) (X.choice j x))
    (n : ℕ) :
    share D e X x ab n = rate D e X x ab n - empirical D X x (e.symm 0) n ∧
    share D e X x bc n = rate D e X x bc n + rate D e X x onlyC n -
      empirical D X x (e.symm 2) n := by
  have hv (j : ℕ) := decompose rel (X.menu j x) (hp j) ⟨X.choice j x,hx j⟩
    ((D.mem_classMenu _ _).mpr ((representatives_nonempty_iff _ _ _).mp ⟨_,ha j⟩))
  constructor
  · rw [share, rate, empirical, visitsBefore_eq_sum_indicator, ← sub_div, ← Finset.sum_sub_distrib]
    exact congrArg (· / (n:ℝ)) (Finset.sum_congr rfl fun j _ => (hv j).1)
  · rw [share, rate, rate, empirical, visitsBefore_eq_sum_indicator, ← add_div, ← sub_div,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact congrArg (· / (n:ℝ)) (Finset.sum_congr rfl fun j _ => (hv j).2)

end CQL.Cycling.Robust.Record
