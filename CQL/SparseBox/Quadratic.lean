module

public import CQL.SparseBox.Existence
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The quadratic in the higher-corank witness

December 24 manuscript, Appendix B.1, physical page 66, lines 3220–3237.
The exact quadratic is homogeneous, nonzero on the unit sphere, and has
the required signs on a box with a sufficiently large aspect ratio.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace CQL.SparseBox

/-- The first coordinate of the displayed quadratic. -/
def quadT (k t x y : ℝ) : ℝ := t ^ 2 + (k - 2) * t * (x + y) - x ^ 2 - y ^ 2

/-- The common two-variable form of the second and third coordinates. -/
def quadX (k t x : ℝ) : ℝ := k * t * x

/-- The leading homogeneous map, in the order (T,X,Y). -/
def quadratic (k : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (quadT k z.1 z.2.1 z.2.2, quadX k z.1 z.2.1, quadX k z.1 z.2.2)

theorem continuous_quadratic (k : ℝ) : Continuous (quadratic k) := by
  unfold quadratic quadT quadX
  fun_prop

theorem quadT_scale (k r t x y : ℝ) :
    quadT k (r*t) (r*x) (r*y) = r^2 * quadT k t x y := by unfold quadT; ring

theorem quadX_scale (k r t x : ℝ) :
    quadX k (r*t) (r*x) = r^2 * quadX k t x := by unfold quadX; ring

theorem quadratic_smul (k r : ℝ) (z : ℝ × ℝ × ℝ) :
    quadratic k (r • z) = r^2 • quadratic k z :=
  Prod.ext (quadT_scale k r _ _ _) (Prod.ext (quadX_scale k r _ _) (quadX_scale k r _ _))

theorem quadratic_neg (k : ℝ) (z : ℝ × ℝ × ℝ) : quadratic k (-z) = quadratic k z := by
  simpa using quadratic_smul k (-1) z

variable {k : ℝ}

private theorem of_quadX_zero (hk : k < 0) {t x : ℝ} (ht : t ≠ 0)
    (he : quadX k t x = 0) : x = 0 :=
  (mul_eq_zero.mp he).resolve_left (mul_ne_zero hk.ne ht)

theorem quadratic_eq_zero_iff (hk : k < 0) (z : ℝ × ℝ × ℝ) :
    quadratic k z = 0 ↔ z = 0 := by
  constructor
  · rcases z with ⟨t,x,y⟩
    intro he
    have eT : quadT k t x y = 0 := congrArg Prod.fst he
    by_cases ht : t = 0
    · subst t
      simp only [quadT, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at eT
      have ex : x ^ 2 = 0 := by nlinarith [sq_nonneg y]
      have ey : y ^ 2 = 0 := by nlinarith [sq_nonneg x]
      exact Prod.ext rfl (Prod.ext (sq_eq_zero_iff.mp ex) (sq_eq_zero_iff.mp ey))
    · have ex := of_quadX_zero hk ht (x := x) (congrArg (fun q => q.2.1) he)
      have ey := of_quadX_zero hk ht (x := y) (congrArg (fun q => q.2.2) he)
      simp [quadT,ex,ey,ht] at eT
  · rintro rfl
    ext <;> simp [quadratic,quadT,quadX]

/-- The norm of the homogeneous map dominates the squared norm globally.
The positive constant may depend on k. -/
theorem quadratic_lower (hk : k < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, c * ‖z‖ ^ 2 ≤ ‖quadratic k z‖ := by
  have hn : (sphere (0 : ℝ × ℝ × ℝ) 1).Nonempty :=
    ⟨(1,0,0), by simp [Prod.norm_def]⟩
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hn
    (continuous_quadratic k).norm.continuousOn
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨‖quadratic k u‖, norm_pos_iff.mpr (mt (quadratic_eq_zero_iff hk u).mp hne), ?_⟩
  intro z
  by_cases hz : z = 0
  · simp [hz]
  let v := ‖z‖⁻¹ • z
  have hv : v ∈ sphere (0 : ℝ × ℝ × ℝ) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hz
  have hzv : ‖z‖ • v = z := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z
  calc
    ‖quadratic k u‖ * ‖z‖ ^ 2 ≤ ‖quadratic k v‖ * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmin hv) (sq_nonneg _)
    _ = ‖quadratic k (‖z‖ • v)‖ := by
      rw [quadratic_smul k ‖z‖ v, norm_smul_of_nonneg (sq_nonneg ‖z‖), mul_comm]
    _ = ‖quadratic k z‖ := by rw [hzv]

private theorem lateral_bound (hk : k < 0) {t x y M : ℝ} (ht : |t| ≤ 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hside : |x| = M ∨ |y| = M) :
    quadT k t x y ≤ 1 + 2 * (2-k) * M - M ^ 2 := by
  have hxy : |x+y| ≤ M+M := (abs_add_le x y).trans (add_le_add hx hy)
  have he : (k-2) * t * (x+y) ≤ 2 * (2-k) * M := by
    calc
      _ ≤ |(k-2) * t * (x+y)| := le_abs_self _
      _ = (2-k) * |t| * |x+y| := by
        rw [abs_mul, abs_mul, abs_of_neg (by linarith : k-2 < 0), neg_sub]
      _ ≤ (2-k) * 1 * (M+M) := mul_le_mul
        (mul_le_mul_of_nonneg_left ht (by linarith)) hxy (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t, mul_self_le_mul_self (abs_nonneg t) ht]
  have hsum : M^2 ≤ x^2 + y^2 := by
    rcases hside with hx'|hy'
    · rw [← hx', sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [← hy', sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
  unfold quadT
  linarith

/-- The aspect ratio is chosen once, before the physical scale or the
parameter perturbation. -/
theorem quadratic_signs (hk : k < 0) :
    ∃ M : ℝ, 0 < M ∧ Signs 1 M (quadT k) (quadX k) (quadX k) := by
  let M := 2 * (2-k) + 2
  have hM : 0 < M := by unfold M; linarith
  have hgap : 1 + 2 * (2-k) * M - M^2 < 0 := by unfold M; nlinarith
  refine ⟨M, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y ht hx hy hside
    exact (lateral_bound hk ht hx hy hside).trans_lt hgap
  · intro t x y ht _ _ ex ey
    have ht' : t ≠ 0 := fun h => by simp [h] at ht
    rw [of_quadX_zero hk ht' ex, of_quadX_zero hk ht' ey]
    simpa [quadT] using sq_pos_of_ne_zero ht'
  all_goals simp [quadX, mul_neg_of_neg_of_pos hk hM]

end CQL.SparseBox
