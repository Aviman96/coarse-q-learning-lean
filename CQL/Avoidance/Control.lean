module

public import CQL.Avoidance.Discount
public import CQL.Avoidance.Remainder
public import CQL.Math.LeftObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The scalar growing observation of the accumulated innovations

The left observation sees only one complex root. The preceding
comparison controls the entire displacement, including neutral modes.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def observed (a : ℕ → ℝ) (z : ℂ) (L : Obs E) (u : ℕ → E) (k : ℕ) :=
  inverseEuler a z (k+1) * L (u (k+1) - u k)

def observedSum (a : ℕ → ℝ) (z : ℂ) (L : Obs E) (u : ℕ → E) (T : ℕ) :=
  ∑ k ∈ Finset.range T, observed a z L u k

theorem observed_sub (a : ℕ → ℝ) (z : ℂ) (L : Obs E) (u v : ℕ → E) (T : ℕ) :
    observedSum a z L (u - v) T = observedSum a z L u T - observedSum a z L v T := by
  unfold observedSum observed
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply,map_sub]
  ring

variable {a : ℕ → ℝ} {c : ℝ} {A : Module.End ℝ E} {η ρ : ℝ}
    {x u : ℕ → E} {T : ℕ} {z : ℂ} {L : Obs E}

theorem observe_step (hz : 0 < z.re) (ha : ∀ k, 0 < a k) (hL : ∀ v, L (A v) = z * L v)
    {k : ℕ} {e : E}
    (hs : x (k+1) - u (k+1) = x k - u k + a k • (A (x k) + e)) :
    inverseEuler a z (k+1) * L (x (k+1)) - inverseEuler a z k * L (x k) -
      observed a z L u k = inverseEuler a z (k+1) * (a k : ℂ) * L e := by
  have he := sub_eq_iff_eq_add.mp hs
  have hf := inverse_step hz ha k
  unfold observed
  rw [he,map_add,map_add,map_sub,map_smul,map_add,hL,map_sub,Complex.real_smul]
  calc
    _ = inverseEuler a z (k+1) * (a k : ℂ) * L e +
        (inverseEuler a z (k+1) * (1 + (a k : ℂ)*z) - inverseEuler a z k) * L (x k) := by ring
    _ = _ := by rw [hf,sub_self,zero_mul,add_zero]

theorem observe_error (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k)
    (hL : ∀ v, L (A v) = z * L v) (hη : 0 ≤ η) (h : Comparison A a T η ρ x u)
    {K : ℝ} (hm : ∀ k ≤ T, discount a c k * ‖x k‖ ≤ K * ρ) (k : ℕ) (hk : k < T) :
    ‖inverseEuler a z (k+1) * L (x (k+1)) - inverseEuler a z k * L (x k) -
      observed a z L u k‖ ≤ (‖L‖ * η * (K * ρ)) * cost a c z k := by
  obtain ⟨e,he,hs⟩ := h.drift k hk
  rw [observe_step (hc.trans hz) ha hL hs,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (ha k).le]
  have hd := discount_pos hc ha k
  have hu : ‖x k‖ ≤ K * ρ / discount a c k := by
    rw [le_div_iff₀ hd,mul_comm]
    exact hm k hk.le
  refine (mul_le_mul_of_nonneg_left ((L.le_opNorm e).trans
    (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hu hη))
    (norm_nonneg _))) (mul_nonneg (norm_nonneg _) (ha k).le)).trans_eq ?_
  unfold cost
  ring

end CQL.Avoidance
