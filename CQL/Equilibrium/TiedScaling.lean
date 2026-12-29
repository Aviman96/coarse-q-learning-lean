module

public import CQL.Equilibrium.TiedBounds
public import CQL.Dynamics.DiagonalContraction
import Mathlib.Tactic.Linarith

/-!
# A contracting coordinate system for all four blocks of B.5

Choose the factor 1+4Cβ on winning coordinates and one elsewhere.
The same fixed original ball works for all sufficiently large β,
including when there are no losing labels.
-/

@[expose] public section
noncomputable section
open Finset Metric Set
open scoped NNReal
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

namespace PositiveDiagonal

variable (d : PositiveDiagonal S)

def transform (L : Valuation S →L[ℝ] Valuation S) : Valuation S →L[ℝ] Valuation S :=
  d.scale.comp (L.comp d.unscale)

omit [Fintype S] in
theorem entry (L : Valuation S →L[ℝ] Valuation S) (i j : S) :
    |d.transform L (Pi.single j 1) i| =
    d.factor i * (d.factor j)⁻¹ * |L (Pi.single j 1) i| := by
  have he : d.unscale (Pi.single j 1) = (d.factor j)⁻¹ • (Pi.single j 1 : Valuation S) := by
    funext k
    by_cases h : k = j
    · subst k
      simp [unscale_apply]
    · simp [unscale_apply, h]
  change |d.scale (L (d.unscale _)) i| = _
  rw [scale_apply, he, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, abs_mul,
    abs_of_pos (mul_pos (d.pos i) (inv_pos.mpr (d.pos j)))]

omit [DecidableEq S] in
theorem derivative {f : Valuation S → Valuation S} {x : Valuation S}
    (h : DifferentiableAt ℝ f (d.unscale x)) :
    HasFDerivAt (d.conjugate f) (d.transform (fderiv ℝ f (d.unscale x))) x :=
  d.scale.hasFDerivAt.comp x (h.hasFDerivAt.comp x d.unscale.hasFDerivAt)

end PositiveDiagonal

namespace TiedBounds
variable {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}

def diagonal (h : TiedBounds T u a r η C) (β : Sensitivity) : PositiveDiagonal S := by
  classical
  have hb : 1 ≤ 1 + 4 * C * (β : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) h.const_pos.le) β.property)
  exact {
    factor := fun i => if i ∈ WinningClasses a then 1 + 4 * C * (β : ℝ) else 1
    bound := 1 + 4 * C * (β : ℝ)
    one_le_bound := hb
    one_le := fun i => by split <;> first | exact hb | exact le_rfl
    le_bound := fun i => by split <;> first | exact hb | exact le_rfl }

variable (h : TiedBounds T u a r η C) (β : Sensitivity)

theorem winner {i : S} (hi : i ∈ WinningClasses a) :
    (h.diagonal β).factor i = (h.diagonal β).bound := by simp [diagonal, hi]

theorem loser {i : S} (hi : i ∉ WinningClasses a) :
    (h.diagonal β).factor i = 1 := by simp [diagonal, hi]

theorem scaled_row (hβ : 1 ≤ β)
    (hs : (h.diagonal β).bound * (C * (β : ℝ) * Real.exp (-((β : ℝ)*η))) ≤ 1/4)
    {v : Valuation S} (hv : v ∈ closedBall u r) (s : S) :
    (∑ k : S, |(h.diagonal β).transform (fderiv ℝ (assessment T β) v) (Pi.single k 1) s|) ≤ 1/2 := by
  classical
  let d := h.diagonal β
  let L := fderiv ℝ (assessment T β) v
  let A (k : S) := |L (Pi.single k 1) s|
  let F (k : S) := d.factor s * (d.factor k)⁻¹ * A k
  have hn (k : S) : 0 ≤ A k := abs_nonneg _
  have small : C * (β : ℝ) * Real.exp (-((β : ℝ)*η)) ≤ 1/4 :=
    (le_mul_of_one_le_left
      (mul_nonneg (mul_nonneg h.const_pos.le β.property) (Real.exp_pos _).le) d.one_le_bound).trans hs
  simp only [PositiveDiagonal.entry]
  change (∑ k, F k) ≤ 1/2
  by_cases hw : s ∈ WinningClasses a
  · have hh : (∑ k, F k) ≤ d.bound * ∑ k, A k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (d.pos s).le (inv_le_one_of_one_le₀ (d.one_le k))).trans
          (d.le_bound s)) (hn k)
    exact (hh.trans ((mul_le_mul_of_nonneg_left (h.winnerRow β hβ v hv s hw)
      d.bound_pos.le).trans hs)).trans (by norm_num)
  · have hz : d.factor s = 1 := h.loser β hw
    let W := Finset.univ.filter fun k => k ∈ WinningClasses a
    let R := Finset.univ.filter fun k => k ∉ WinningClasses a
    have split : (∑ k, F k) = (∑ k ∈ W, F k) + ∑ k ∈ R, F k :=
      (Finset.sum_filter_add_sum_filter_not _ (fun k => k ∈ WinningClasses a) F).symm
    have hW : (∑ k ∈ W, F k) ≤ 1/4 := by
      have sub : (∑ k ∈ W, A k) ≤ C * (β : ℝ) :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ W) fun k _ _ => hn k).trans (h.row β hβ v hv s)
      calc
        _ = d.bound⁻¹ * ∑ k ∈ W, A k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have eq : d.factor k = d.bound := h.winner β (Finset.mem_filter.mp hk).2
          unfold F
          rw [hz, eq, one_mul]
        _ ≤ d.bound⁻¹ * (C * (β : ℝ)) :=
          mul_le_mul_of_nonneg_left sub (inv_pos.mpr d.bound_pos).le
        _ ≤ 1/4 := by
          rw [inv_mul_le_iff₀ d.bound_pos]
          change C * (β : ℝ) ≤ (1 + 4*C*(β : ℝ)) * (1/4)
          linarith
    have hR : (∑ k ∈ R, F k) ≤ 1/4 := by
      have out (k : S) (hk : k ∈ R) : k ∉ WinningClasses a := (Finset.mem_filter.mp hk).2
      have eq : (∑ k ∈ R, F k) = ∑ k ∈ R, A k := by
        apply Finset.sum_congr rfl
        intro k hk
        have ek : d.factor k = 1 := h.loser β (out k hk)
        unfold F
        rw [hz, ek, inv_one, one_mul, one_mul]
      rw [eq]
      exact (h.loserCols β hβ v hv s R out).trans small
    rw [split]
    linarith only [hW, hR]

theorem contracting (hβ : 1 ≤ β)
    (hs : (h.diagonal β).bound * (C * (β : ℝ) * Real.exp (-((β : ℝ)*η))) ≤ 1/4) :
    LipschitzOnWith (1/2 : ℝ≥0) ((h.diagonal β).conjugate (assessment T β))
      ((h.diagonal β).unscale ⁻¹' closedBall u r) := by
  let d := h.diagonal β
  have cv : Convex ℝ (d.unscale ⁻¹' closedBall u r) :=
    (convex_closedBall u r).linear_preimage d.unscale.toLinearMap
  have deriv (x) := d.derivative (x := x) (hasFDerivAt_assessment T β (d.unscale x)).differentiableAt
  refine cv.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _ => (deriv x).differentiableAt) ?_
  intro x hx
  change ‖fderiv ℝ (d.conjugate (assessment T β)) x‖ ≤ (1/2 : ℝ)
  rw [(deriv x).fderiv]
  exact opNorm_le_of_rowSums _ (by norm_num) (h.scaled_row β hβ hs hx)

end TiedBounds
end CQL
