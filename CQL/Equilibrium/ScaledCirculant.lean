module

public import CQL.Equilibrium.ScaledInstability

/-!
# A circulant criterion for the two fixed supports

Only the center is circulant. On the common neighborhood all permitted
payoffs and positive masses may vary independently subject to unit mass.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled

variable {H : MenuSupport (Fin 3)}

theorem circulant_plane (p : Parameters H) (y : Three) (k l : ℝ)
    (h : LinearMap.toMatrix' (fderiv ℝ (assessment (plant p) 1) y).toLinearMap =
      !![-2*k, k+l, k-l; k-l, -2*k, k+l; k+l, k-l, -2*k]) :
    plane p y = !![-3*k-l, 2*l; -2*l, -3*k+l] := by
  ext i j
  rw [plane,relative_entries,h]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.castSucc] <;> ring

theorem circulant_family (T : ReducedTree (Fin 3)) (c k l : ℝ)
    (hy : assessment T 1 (fun _ => c) = fun _ => c)
    (h : LinearMap.toMatrix' (fderiv ℝ (assessment T 1) (fun _ => c)).toLinearMap =
      !![-2*k, k+l, k-l; k-l, -2*k, k+l; k+l, k-l, -2*k])
    (hk : k < 0) (hl : l ≠ 0) : Family T.parameters := by
  let y : Three := fun _ => c
  have he := circulant_plane T.parameters y k l h
  refine family T.parameters y hy ?_ ?_ <;> rw [he]
  · simp [Matrix.trace, Fin.sum_univ_two]
    linarith
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
    nlinarith [sq_pos_of_ne_zero hl]

end CQL.Scaled
