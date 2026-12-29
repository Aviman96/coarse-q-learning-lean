module

public import CQL.TransverseEscape.Conjugate
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Positive definite solution of the Lyapunov equation

December 24, Appendix A, “Attainability and stochastic selection”,
physical p. 59, lines 2592–2595. The expanding coordinates from
`pair_coords` first give a strictly positive quadratic form.
The Cayley transform (1 − A)(1 + A)⁻¹ decreases the norm strictly away from
zero. Applied to both arguments, it preserves a homogeneous solution and
decreases the diagonal values of a solution with positive right hand side.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

private theorem nearest_zero {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {s : Set X} (hc : IsClosed s) (hn : s.Nonempty) :
    ∃ z ∈ s, ∀ w ∈ s, ‖z‖ ≤ ‖w‖ := by
  obtain ⟨z,hz,he⟩ := hc.exists_infDist_eq_dist hn 0
  refine ⟨z,hz,fun w hw => ?_⟩
  have h := he.ge.trans (Metric.infDist_le_dist_of_mem hw)
  simpa only [dist_zero_left] using h

section Inner
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]

private theorem continuous_form (P : BilinForm ℝ U) :
    Continuous (fun z : U × U => P z.1 z.2) := by
  let L : U →ₗ[ℝ] (U →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap.toLinearMap.comp P
  exact (L.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd

variable (A : U →L[ℝ] U)

omit [FiniteDimensional ℝ U] in
private theorem cayley_lt (ha : ∀ x ≠ 0, 0 < ⟪x,A x⟫) {x : U} (hx : x ≠ 0) :
    ‖x - A x‖ < ‖x + A x‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_add_sq_real]
  linarith only [ha x hx]

private theorem cayley_preimage (ha : ∀ x ≠ 0, 0 < ⟪x,A x⟫) (z : U) :
    ∃ x, x + A x = z := by
  let L : Module.End ℝ U := LinearMap.id + A.toLinearMap
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have hc := cayley_lt A ha hn
    change x + A x = 0 at hx
    rw [hx,norm_zero] at hc
    exact hc.not_ge (norm_nonneg _)
  exact LinearMap.surjective_of_injective hi z

omit [FiniteDimensional ℝ U] in
private theorem cayley_identity (P : BilinForm ℝ U) (x y : U) :
    P (x + A x) (y + A y) - P (x - A x) (y - A y) =
      2 * (P (A x) y + P x (A y)) := by
  simp only [BilinForm.add_left,BilinForm.add_right,BilinForm.sub_left,BilinForm.sub_right]
  ring

/-- The linear operator representing the bilinear Lyapunov equation. -/
def lyapunovOp : Module.End ℝ (BilinForm ℝ U) where
  toFun P := P.compLeft A.toLinearMap + P.compRight A.toLinearMap
  map_add' P Q := by
    apply BilinForm.ext
    intro x y
    change P (A x) y + Q (A x) y + (P x (A y) + Q x (A y)) =
      P (A x) y + P x (A y) + (Q (A x) y + Q x (A y))
    ring
  map_smul' r P := by
    apply BilinForm.ext
    intro x y
    exact (mul_add r (P (A x) y) (P x (A y))).symm

/-- Injectivity holds on all bilinear forms, including the alternating ones. -/
theorem lyapunovOp_injective (ha : ∀ x ≠ 0, 0 < ⟪x,A x⟫) :
    Function.Injective (lyapunovOp A) := by
  let := FiniteDimensional.proper ℝ U
  intro P₁ P₂ heq
  let P := P₁ - P₂
  have hp : lyapunovOp A P = 0 :=
    (map_sub (lyapunovOp A) P₁ P₂).trans (sub_eq_zero.mpr heq)
  apply sub_eq_zero.mp
  change P = 0
  apply BilinForm.ext
  intro u v
  change P u v = 0
  by_contra hn
  -- Preserve the nonzero level while decreasing both coordinate norms.
  -- A closest pair in that closed level set rules this out.
  let s := {z : U × U | P z.1 z.2 = P u v}
  have hc : IsClosed s := isClosed_eq (continuous_form P) continuous_const
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := nearest_zero hc ⟨(u,v),rfl⟩
  change P a b = P u v at hab
  obtain ⟨x,rfl⟩ := cayley_preimage A ha a
  obtain ⟨y,rfl⟩ := cayley_preimage A ha b
  have hx : x ≠ 0 := by
    intro he
    apply hn
    simp [← hab,he]
  have hy : y ≠ 0 := by
    intro he
    apply hn
    simp [← hab,he]
  have hxy : P (A x) y + P x (A y) = 0 :=
    congrArg (fun B : BilinForm ℝ U => B x y) hp
  have hm : (x - A x,y - A y) ∈ s := by
    change P (x - A x) (y - A y) = P u v
    linarith only [hab,hxy,cayley_identity A P x y]
  have hl := hmin _ hm
  rw [Prod.norm_def,Prod.norm_def] at hl
  exact (max_lt ((cayley_lt A ha hx).trans_le (le_max_left _ ‖y + A y‖))
    ((cayley_lt A ha hy).trans_le (le_max_right ‖x + A x‖ _))).not_ge hl

/-- For an accretive operator with strictly positive quadratic form, a positive
right hand side forces positivity of every solution. -/
theorem lyapunovOp_positive (ha : ∀ x ≠ 0, 0 < ⟪x,A x⟫)
    (P : BilinForm ℝ U) (hp : ∀ x ≠ 0, 0 < lyapunovOp A P x x) :
    ∀ x ≠ 0, 0 < P x x := by
  let := FiniteDimensional.proper ℝ U
  have step (z : U) (hz : z ≠ 0) : ∃ w, ‖w‖ < ‖z‖ ∧ P w w < P z z := by
    obtain ⟨x,rfl⟩ := cayley_preimage A ha z
    have hx : x ≠ 0 := by
      intro he
      simp [he] at hz
    refine ⟨x - A x,cayley_lt A ha hx,?_⟩
    have h : 0 < P (A x) x + P x (A x) := hp x hx
    linarith only [cayley_identity A P x x,h]
  -- The only possible nearest point of a diagonal sublevel set is zero.
  have hnonneg (u : U) : 0 ≤ P u u := by
    let s := {z : U | P z z ≤ P u u}
    have hc : IsClosed s := isClosed_le
      ((continuous_form P).comp (continuous_id.prodMk continuous_id)) continuous_const
    obtain ⟨z,hz,hmin⟩ := nearest_zero hc ⟨u,show P u u ≤ P u u from le_rfl⟩
    change P z z ≤ P u u at hz
    by_cases h : z = 0
    · simpa [h] using hz
    obtain ⟨w,hw,hw'⟩ := step z h
    exact (hw.not_ge (hmin w (hw'.le.trans hz))).elim
  intro u hu
  obtain ⟨w,_,hw⟩ := step u hu
  exact (hnonneg w).trans_lt hw

/-- Solve the continuous-time Lyapunov equation for any symmetric positive
definite right hand side. No self-adjointness of A is required. -/
theorem exists_lyapunov_form (ha : ∀ x ≠ 0, 0 < ⟪x,A x⟫)
    (Q : BilinForm ℝ U) (hs : Q.IsSymm) (hq : ∀ x ≠ 0, 0 < Q x x) :
    ∃ P : BilinForm ℝ U, P.IsSymm ∧ (∀ x ≠ 0, 0 < P x x) ∧
      ∀ x y, P (A x) y + P x (A y) = Q x y := by
  have hi := lyapunovOp_injective A ha
  obtain ⟨P,hP⟩ := LinearMap.surjective_of_injective hi Q
  have he (x y : U) : P (A x) y + P x (A y) = Q x y :=
    congrArg (fun B : BilinForm ℝ U => B x y) hP
  refine ⟨P,?_,lyapunovOp_positive A ha P (by rw [hP]; exact hq),he⟩
  apply BilinForm.isSymm_iff_flip.mpr
  apply hi
  rw [hP]
  apply BilinForm.ext
  intro x y
  change P y (A x) + P (A y) x = Q x y
  rw [add_comm,he,hs.eq]

/-- A symmetric solution with identity right hand side gives the uniform
factor in the expanding inner product whenever the solution is positive. -/
theorem lyapunov_expansion (P : BilinForm ℝ U) (hs : P.IsSymm)
    (heq : ∀ x y, P (A x) y + P x (A y) = ⟪x,y⟫) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, 2 * d * P x x ≤ P x (A x) := by
  let L : U →L[ℝ] (U →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp P)
  let C := ‖L‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨1 / (4 * C),by positivity,fun x => ?_⟩
  have h := heq x x
  rw [hs.eq (A x) x,real_inner_self_eq_norm_sq] at h
  have hu : P x x ≤ C * ‖x‖ ^ 2 := by
    calc
      P x x ≤ ‖L x x‖ := le_abs_self _
      _ ≤ ‖L x‖ * ‖x‖ := (L x).le_opNorm x
      _ ≤ ‖L‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)
      _ ≤ C * ‖x‖ ^ 2 := by
        unfold C
        linarith only [sq_nonneg ‖x‖]
  calc
    _ ≤ 2 * (1 / (4 * C)) * (C * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = ‖x‖ ^ 2 / 2 := by field_simp; norm_num
    _ = P x (A x) := by linarith only [h]

end Inner

open ExpandingVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pull the solution back to the expanding subspace in its original coordinates.
The spectral construction supplies strict positivity in auxiliary coordinates. -/
theorem exists_fast_lyapunov_form (J : Module.End ℝ E)
    (Q : BilinForm ℝ (plus J)) (hs : Q.IsSymm) (hq : ∀ x ≠ 0, 0 < Q x x) :
    ∃ P : BilinForm ℝ (plus J), P.IsSymm ∧ (∀ x ≠ 0, 0 < P x x) ∧
      ∀ x y, P (fast J x) y + P x (fast J y) = Q x y := by
  obtain ⟨d,hd,e,_,he,_⟩ := pair_coords J
  have ha (x : Orthogonal (plus J)) (hx : x ≠ 0) :
      0 < ⟪x,transport e (fast J) x⟫ := by
    have hu := he (e.symm x)
    rw [e.apply_symm_apply] at hu
    rw [transport_apply]
    have hn := norm_pos_iff.mpr hx
    exact lt_of_lt_of_le (by positivity) hu
  let R := Q.comp e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.toLinearMap
  have hr : R.IsSymm := ⟨fun x y => hs.eq (e.symm x) (e.symm y)⟩
  have hp (x) (hx : x ≠ 0) : 0 < R x x := hq (e.symm x) (by simpa using hx)
  obtain ⟨P,hP,hpos,heq⟩ := exists_lyapunov_form _ ha R hr hp
  refine ⟨P.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap,
    ⟨fun x y => hP.eq (e x) (e y)⟩,fun x hx => hpos (e x) (by simpa using hx),?_⟩
  intro x y
  have h := heq (e x) (e y)
  change P (transport e (fast J) (e x)) (e y) + P (e x) (transport e (fast J) (e y)) =
    Q (e.symm (e x)) (e.symm (e y)) at h
  rw [transport_apply,transport_apply,e.symm_apply_apply,e.symm_apply_apply] at h
  exact h

/-- In any prescribed Euclidean coordinates on the expanding subspace, the
right hand side of the Lyapunov equation can be taken to be the identity. -/
theorem exists_fast_lyapunov_identity (J : Module.End ℝ E)
    (e : plus J ≃L[ℝ] Orthogonal (plus J)) :
    ∃ P : BilinForm ℝ (Orthogonal (plus J)), P.IsSymm ∧ (∀ x ≠ 0, 0 < P x x) ∧
      ∀ x y, P (transport e (fast J) x) y + P x (transport e (fast J) y) = ⟪x,y⟫ := by
  let I : BilinForm ℝ (Orthogonal (plus J)) := innerₗ _
  let Q := I.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
  have hs : Q.IsSymm := ⟨fun x y => real_inner_comm (e y) (e x)⟩
  have hq (x) (hx : x ≠ 0) : 0 < Q x x := by
    change 0 < ⟪e x,e x⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by simpa using hx))
  obtain ⟨P,hP,hpos,heq⟩ := exists_fast_lyapunov_form J Q hs hq
  refine ⟨P.comp e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.toLinearMap,
    ⟨fun x y => hP.eq (e.symm x) (e.symm y)⟩,
    fun x hx => hpos (e.symm x) (by simpa using hx),?_⟩
  intro x y
  change P (e.symm (transport e (fast J) x)) (e.symm y) +
    P (e.symm x) (e.symm (transport e (fast J) y)) = ⟪x,y⟫
  rw [transport_apply,transport_apply,e.symm_apply_apply,e.symm_apply_apply,heq]
  change ⟪e (e.symm x),e (e.symm y)⟫ = _
  rw [e.apply_symm_apply,e.apply_symm_apply]

open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix formulation in an arbitrary basis of the expanding subspace. -/
theorem exists_fast_lyapunov_matrix (J : Module.End ℝ E) (b : Module.Basis ι ℝ (plus J))
    (Q : Matrix ι ι ℝ) (hq : Q.PosDef) :
    ∃ P : Matrix ι ι ℝ, P.PosDef ∧
      (LinearMap.toMatrix b b (fast J))ᵀ * P + P * LinearMap.toMatrix b b (fast J) = Q := by
  have hs : (Q.toBilin b).IsSymm :=
    (Matrix.isSymm_toBilin_iff_isSymm b).mpr
      (Matrix.isHermitian_iff_isSymm.mp hq.isHermitian)
  have hp : (Q.toBilin b).toQuadraticMap.PosDef := by
    rw [BilinForm.posDef_toQuadraticMap_iff_matrix b _ hs,BilinForm.toMatrix_toBilin]
    exact hq
  obtain ⟨P,hP,hpos,heq⟩ := exists_fast_lyapunov_form J (Q.toBilin b) hs hp
  refine ⟨P.toMatrix b,(BilinForm.posDef_toQuadraticMap_iff_matrix b P hP).mp hpos,?_⟩
  have he : P.compLeft (fast J) + P.compRight (fast J) = Q.toBilin b := BilinForm.ext heq
  rw [← BilinForm.toMatrix_compLeft,← BilinForm.toMatrix_compRight,
    ← map_add,he,BilinForm.toMatrix_toBilin]

/-- The printed Lyapunov equation in Appendix A, with identity right hand side. -/
theorem exists_fast_lyapunov_matrix_one (J : Module.End ℝ E)
    (b : Module.Basis ι ℝ (plus J)) :
    ∃ P : Matrix ι ι ℝ, P.PosDef ∧
      (LinearMap.toMatrix b b (fast J))ᵀ * P + P * LinearMap.toMatrix b b (fast J) = 1 :=
  exists_fast_lyapunov_matrix J b 1 Matrix.PosDef.one

end CQL.TransverseEscape
