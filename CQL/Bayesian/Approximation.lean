module

public import CQL.Bayesian.LawBalls
import Mathlib.Tactic.Linarith

/-!
# Dense positivity, including boundary centers

Mix with the uniform distribution at any weight in (0,1].
The displacement is at most that weight. Singleton alphabets need
no exceptional convention.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open Set Metric
variable {S Y : Type*} [Fintype S] [Fintype Y]

omit [Fintype S] in
theorem uniform_mixing [Nonempty Y] (q : S → Law Y) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ p : S → Law Y, (∀ i j, (p i).mass j =
      (1-t)*(q i).mass j + t*(Fintype.card Y : ℝ)⁻¹) ∧
      (∀ i j, 0 < (p i).mass j) ∧ ∀ i j, |(p i).mass j - (q i).mass j| ≤ t := by
  let c := (Fintype.card Y : ℝ)
  have hc : 1 ≤ c := by unfold c; exact_mod_cast (show 1 ≤ Fintype.card Y from Fintype.card_pos)
  have hp := lt_of_lt_of_le zero_lt_one hc
  have hc' : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  let u (i : S) (j : Y) := (1-t)*(q i).mass j + t*c⁻¹
  have hu (i : S) (j : Y) : 0 < u i j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') ((q i).nonneg j))
      (mul_pos ht (inv_pos.mpr hp))
  have hs (i : S) : ∑ j, u i j = 1 := by
    simp only [u,Finset.sum_add_distrib,← Finset.mul_sum, (q i).total,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (1-t)*1 + t*(c*c⁻¹) = 1
    rw [mul_inv_cancel₀ hp.ne']
    ring
  refine ⟨fun i => ⟨u i, fun j => (hu i j).le,hs i⟩,fun _ _ => rfl,hu,?_⟩
  intro i j
  change |u i j - (q i).mass j| ≤ t
  rw [show u i j - (q i).mass j = t*(c⁻¹ - (q i).mass j) by unfold u; ring,
    abs_mul,abs_of_pos ht]
  apply mul_le_of_le_one_right ht.le
  rw [abs_le]
  constructor <;> linarith [(q i).nonneg j,(q i).le_one j,inv_pos.mpr hp]

theorem dense_positive [Nonempty Y] (q : S → Law Y) {r : ℝ} (hr : 0 < r) :
    ∃ p : S → Law Y, (∀ i j, 0 < (p i).mass j) ∧ dist (weights p) (weights q) < r := by
  obtain ⟨p,_,h,hp⟩ := uniform_mixing q (lt_min (half_pos hr) one_pos) (min_le_right _ _)
  refine ⟨p,h,(dist_pi_lt_iff hr).mpr fun i => (dist_pi_lt_iff hr).mpr fun j => ?_⟩
  rw [Real.dist_eq]
  exact (hp i j).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))

end CQL.Bayesian.Thickness
