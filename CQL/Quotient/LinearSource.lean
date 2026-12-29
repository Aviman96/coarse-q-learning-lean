module

public import CQL.Dynamics.LocalSpectrum
public import CQL.Math.EscapePotential
import CQL.Dynamics.RelativePair
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic form for any planar source

December 24, E.5, p. 102, lines 5757–5763. If A is a planar source,
let t and d be its trace and determinant. Both are positive. With
B = t I − A, Cayley–Hamilton gives BA = d I. Consequently the derivative
of d |u|² + |Bu|² along Au is exactly 2td |u|². Here |·| is Euclidean,
while the ambient norm on the product is the supremum norm.
-/

@[expose] public section

noncomputable section

open Polynomial Module
namespace CQL.PlanarSource

abbrev Plane := ℝ × ℝ

/-- Only the sign and the quadratic identity are needed for the estimate. -/
structure Form (A : Plane →L[ℝ] Plane) where
  t : ℝ
  d : ℝ
  trace_pos : 0 < t
  det_pos : 0 < d
  identity : ∀ u, t • A u - A (A u) = d • u

theorem form_of_source {A : Plane →L[ℝ] Plane}
    (hs : ∀ z ∈ complexCharacteristicRoots A.toLinearMap, 0 < z.re) :
    Nonempty (Form A) := by
  let L := A.toLinearMap
  let M := LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) L
  let t := M.trace
  let d := M.det
  have hp : L.charpoly = X ^ 2 - C t * X + C d := by
    rw [← LinearMap.charpoly_toMatrix _ (Basis.finTwoProd ℝ)]
    exact Matrix.charpoly_fin_two _
  have roots (z : ℂ) : z ∈ complexCharacteristicRoots L ↔
      z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0 := by
    rw [complexCharacteristicRoots, mem_aroots,
      and_iff_right (LinearMap.charpoly_monic _).ne_zero, hp]
    simp only [map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
  have hcard : (complexCharacteristicRoots L).card = 2 := by
    rw [complexCharacteristicRoots, aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      natDegree_map, ← LinearMap.charpoly_toMatrix _ (Basis.finTwoProd ℝ),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hcard]; decide :
    0 < (complexCharacteristicRoots L).card)
  have he := (roots z).mp hz
  have hw : (t : ℂ) - z ∈ complexCharacteristicRoots L := by
    rw [roots]
    convert he using 1
    ring
  have hz' := hs z hz
  have hw' := hs _ hw
  have hpair : ThreeClass.Pair t d z ((t : ℂ) - z) := by
    refine ⟨by ring, ?_, hz'.ne', hw'.ne'⟩
    linear_combination -he
  have ht : 0 < t := hpair.trace.symm ▸ add_pos hz' hw'
  have hd : 0 < d := hpair.determinant.symm ▸
    add_pos_of_pos_of_nonneg (mul_pos hz' hw') (sq_nonneg _)
  refine ⟨t, d, ht, hd, ?_⟩
  intro u
  have h := LinearMap.aeval_self_charpoly L
  rw [hp, map_add, map_sub, map_pow, map_mul, aeval_C, aeval_C, aeval_X, sq] at h
  have hu := DFunLike.congr_fun h u
  change A (A u) - t • A u + d • u = 0 at hu
  rw [← neg_sub, eq_neg_of_add_eq_zero_left hu, neg_neg]

namespace Form

open CQL.Escape
variable {A : Plane →L[ℝ] Plane} (P : Form A)

def B : Plane →L[ℝ] Plane := P.t • ContinuousLinearMap.id ℝ _ - A

def value (u : Plane) : ℝ := P.d * energy u + energy (P.B u)

def slope (u w : Plane) : ℝ := 2 * (P.d * pairing u w + pairing (P.B u) (P.B w))

def size : ℝ := P.d + ‖P.B‖ ^ 2

theorem size_pos : 0 < P.size := add_pos_of_pos_of_nonneg P.det_pos (sq_nonneg _)

theorem continuous_value : Continuous P.value :=
  (continuous_const.mul continuous_energy).add (continuous_energy.comp P.B.continuous)

@[simp] theorem value_zero : P.value 0 = 0 := by simp [value, energy]

theorem lower (u : Plane) : P.d * ‖u‖ ^ 2 ≤ P.value u :=
  (mul_le_mul_of_nonneg_left (norm_sq_le_energy u) P.det_pos.le).trans
    (le_add_of_nonneg_right (energy_nonneg _))

theorem value_pos {u : Plane} (hu : u ≠ 0) : 0 < P.value u :=
  (mul_pos P.det_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le (P.lower u)

private theorem pairing_bound (u w : Plane) :
    |pairing u w| ≤ 2 * ‖u‖ * ‖w‖ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  simp only [← Real.norm_eq_abs]
  exact add_le_add (mul_le_mul (norm_fst_le u) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le u) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))

private theorem sum_bound (u w : Plane) :
    |P.d * pairing u w + pairing (P.B u) (P.B w)| ≤ 2 * P.size * ‖u‖ * ‖w‖ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos P.det_pos]
  calc
    _ ≤ P.d * (2 * ‖u‖ * ‖w‖) + 2 * ‖P.B u‖ * ‖P.B w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (pairing_bound u w) P.det_pos.le) (pairing_bound _ _)
    _ ≤ P.d * (2 * ‖u‖ * ‖w‖) + 2 * (‖P.B‖ * ‖u‖) * (‖P.B‖ * ‖w‖) := by
      gcongr <;> exact P.B.le_opNorm _
    _ = _ := by unfold size; ring

theorem upper (u : Plane) : P.value u ≤ 2 * P.size * ‖u‖ ^ 2 := by
  have h := (le_abs_self _).trans (P.sum_bound u u)
  simpa only [pairing, value, energy, sq, mul_assoc] using h

theorem slope_linear (u : Plane) : P.slope u (A u) = 2 * P.t * P.d * energy u := by
  have he : P.B (A u) = P.d • u := P.identity _
  rw [slope, he]
  simp [B, pairing, energy]
  ring

theorem slope_error (u w : Plane) : |P.slope u w| ≤ 4 * P.size * ‖u‖ * ‖w‖ := by
  rw [slope, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (P.sum_bound u w) zero_le_two).trans_eq (by ring)

theorem slope_sub (u w z : Plane) : P.slope u (w-z) = P.slope u w - P.slope u z := by
  simp only [slope, pairing, map_sub, Prod.fst_sub, Prod.snd_sub]
  ring

end Form
end CQL.PlanarSource
