module

public import CQL.Probability.CalendarTail
public import CQL.Avoidance.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The harmonic calendar block

The next n observations at date n have total gain at most one. Once
the initial mass is at most n, every gain in this block is at least
one third of the reciprocal date. A telescoping bound controls the
infinite square tail at the same scale.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Probability
open scoped Topology
variable {I : Type*} [Fintype I] [Nonempty I] (κ : Prior I) {n : ℕ}

def mesh (κ : Prior I) (n k : ℕ) := commonGain κ (n+k)
def scale (n : ℕ) := Real.sqrt (1/(n:ℝ))

theorem scale_pos (hn : 0 < n) : 0 < scale n := by unfold scale; positivity

theorem scale_sq (n : ℕ) : scale n ^ 2 = 1/(n:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem mesh_pos (n k : ℕ) : 0 < mesh κ n k := by
  have h := priorMass_pos κ
  unfold mesh commonGain
  positivity

theorem mesh_atTop (n : ℕ) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, mesh κ n j) atTop atTop := by
  have h := priorMass_pos κ
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k => (mesh_pos κ n k).le)).mp ?_
  intro hs
  have hu : Summable (fun k : ℕ => 1/|(k:ℝ)+(priorMass κ+n+1)| ^ (1:ℝ)) :=
    hs.congr fun k => by
      rw [Real.rpow_one,abs_of_pos (by positivity),mesh,commonGain,Nat.cast_add]
      ring
  exact (lt_irrefl (1:ℝ)) ((Real.summable_one_div_nat_add_rpow _ _).1 hu)

theorem mesh_upper (hn : 0 < n) (k : ℕ) : mesh κ n k ≤ 1/(n:ℝ) := by
  rw [mesh,commonGain,Nat.cast_add]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [priorMass_pos κ,(Nat.cast_nonneg (α := ℝ) k)])

theorem mesh_lower (hn : 0 < n) (hκ : priorMass κ ≤ n) {k : ℕ} (hk : k < n) :
    1/(3*(n:ℝ)) ≤ mesh κ n k := by
  have h := priorMass_pos κ
  rw [mesh,commonGain,Nat.cast_add]
  have he : (k : ℝ)+1 ≤ n := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem mesh_sum (hn : 0 < n) {l : ℕ} (hl : l ≤ n) :
    ∑ j ∈ Finset.range l, mesh κ n j ≤ 1 := by
  refine (Finset.sum_le_sum (fun j _ => mesh_upper κ hn j)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hl)

theorem mesh_sq_partial (hn : 0 < n) (k : ℕ) :
    ∑ j ∈ Finset.range k, mesh κ n j ^ 2 ≤ scale n ^ 2 := by
  let a (j : ℕ) := priorMass κ+n+j
  have ha (j : ℕ) : 0 < a j := by
    have := priorMass_pos κ
    unfold a
    positivity
  have he (j : ℕ) : mesh κ n j ^ 2 ≤ 1 / a j - 1 / a (j+1) := by
    have hj := ha j
    have hu : a (j+1) = a j+1 := by unfold a; push_cast; ring
    have hv : mesh κ n j = 1/(a j+1) := by rw [mesh,commonGain,Nat.cast_add]; unfold a; ring
    rw [hu,hv]
    field_simp
    linarith
  refine (Finset.sum_le_sum (fun j _ => he j)).trans ?_
  rw [Finset.sum_range_sub',scale_sq]
  refine (sub_le_self _ (one_div_pos.mpr (ha _)).le).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by simp [a,(priorMass_pos κ).le])

theorem mesh_sq_tail (hn : 0 < n) :
    ∑' j, commonGain κ (n+j) ^ 2 ≤ scale n ^ 2 := by
  have h := (summable_commonGain_sq κ).comp_injective (add_right_injective n)
  exact le_of_tendsto' h.hasSum.tendsto_sum_nat (mesh_sq_partial κ hn)

end CQL.Avoidance
