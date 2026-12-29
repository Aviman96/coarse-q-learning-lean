module

public import CQL.Bayesian.Assurance
public import CQL.Bayesian.Forecast
public import CQL.Bayesian.Plan

/-!
# Uniform posterior accuracy on the prescribed realization

A concentration test does not force a large sample size near a vertex
of the simplex. At such a target every realized observation on the
prescribed path already pays exactly the target value.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open Filter MeasureTheory Set
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}

def gap (σ : ChoiceProfile T.support) (s : S) (d : Draw α Y) :=
  D.receipt s d - D.value σ s * hit s d

def ceiling (σ : ChoiceProfile T.support) (α : Law (Selector T.support)) :=
  ∑ s, ∑ d : Draw α Y, |D.gap σ s d|

theorem ceiling_nonneg (σ : ChoiceProfile T.support) (α : Law (Selector T.support)) :
    0 ≤ D.ceiling σ α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gap_le (σ : ChoiceProfile T.support) (s : S) (d : Draw α Y) :
    |D.gap σ s d| ≤ D.ceiling σ α := by
  refine le_trans (Finset.single_le_sum (f := fun z => |D.gap σ s z|)
    (fun z _ => abs_nonneg _) (Finset.mem_univ d)) ?_
  exact Finset.single_le_sum (f := fun i => ∑ z : Draw α Y, |D.gap σ i z|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)

theorem gap_total (σ : ChoiceProfile T.support) (s : S) (x : ℕ → Draw α Y) (n : ℕ) :
    totalAt (D.receipt s) x n - D.value σ s * totalAt (hit s) x n =
      totalAt (D.gap σ s) x n := by
  rw [totalAt,totalAt,totalAt,Finset.mul_sum,← Finset.sum_sub_distrib]
  rfl

theorem gap_early (σ : ChoiceProfile T.support) (s : S) (x : ℕ → Draw α Y) (n : ℕ) :
    |totalAt (D.gap σ s) x n| ≤ n * D.ceiling σ α := by
  unfold totalAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun k _ => D.gap_le σ s (x k))

variable {D} {x : ℕ → Draw α Y}

theorem Typical.vertex (hx : D.Typical σ x) (h : Marginals α σ) (s : S)
    (hi : ¬ diffuse (D.pool σ s)) (k : ℕ) : D.gap σ s (x k) = 0 := by
  have hp := D.experiment_support h _ (hx.live k)
  by_cases he : prescribed (x k) = s
  · rw [he] at hp
    have hu : D.reward ((x k).2.2 s) = D.value σ s := deterministic_reward hi _ hp
    simp [gap,receipt,hit,he,hu]
  simp [gap,receipt,hit,he]

omit [Fintype Y] in
theorem hit_nonneg (x : ℕ → Draw α Y) (s : S) (n : ℕ) :
    0 ≤ totalAt (hit s) x n := by
  refine Finset.sum_nonneg fun k _ => ?_
  unfold hit
  split <;> norm_num

variable [DecidableEq Y] [Nonempty Y] {a : S → Y → ℝ} {u : ℝ}

theorem Typical.control (hx : D.Typical σ x) (h : Marginals α σ)
    (hu : 0 < u) (ha : PositiveShapes a) {N : ℕ}
    (ht : ∀ n ≥ N, D.Accurate σ u n x)
    (hb : ∀ s, |prediction D.reward a s - D.value σ s| < u ∧
      (diffuse (D.pool σ s) → N * D.ceiling σ α / u + 1 < shapeMass a s)) (s : S) (n : ℕ) :
    |D.values a x (intended x) n s - D.value σ s| < 2*u := by
  rw [D.intended_values ha]
  have hc := hit_nonneg x s n
  have hk := ha.mass s
  apply harmonic_error hk hc (hb s).1
  rcases le_or_gt N n with hl|hl
  · exact (ht n hl s).trans (le_add_of_nonneg_right (mul_pos hu hk).le)
  rw [gap_total]
  by_cases hi : diffuse (D.pool σ s)
  · have he := (hb s).2 hi
    have hn := (div_lt_iff₀ hu).mp ((lt_add_one _).trans he)
    rw [mul_comm (shapeMass a s)] at hn
    exact (D.gap_early σ s x n).trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl.le) (D.ceiling_nonneg σ α)).trans
        (hn.le.trans (le_add_of_nonneg_left (mul_nonneg hu.le hc))))
  have he : totalAt (D.gap σ s) x n = 0 :=
    Finset.sum_eq_zero fun k _ => hx.vertex h s hi k
  rw [he,abs_zero]
  positivity

end CQL.Bayesian.Model
