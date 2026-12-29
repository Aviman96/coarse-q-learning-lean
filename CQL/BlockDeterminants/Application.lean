module

public import CQL.BlockDeterminants.Normalize
public import CQL.BlockDeterminants.Tests

/-!
# Nondegeneracy at a critical point

December 24, physical pages 64–65, lines 3038–3081. One generic set
works for every sensitivity and valuation. The connected case includes
the first application to the principal cofactors on lines 3084–3090.
The general continuous polynomial test can be used without connectedness.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical Regularity MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (a : Omitted H)

theorem inactive_jacobian (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    {i : S} (hi : ¬Active T.support i) (j : S) : jacobian T β v i j = 0 := by
  have he : (fun y => evaluate T (y,(β:ℝ))) = assessment T β := funext (evaluate_at T β)
  have hh := (analytic_evaluate T (v,(β:ℝ))).differentiableAt.hasFDerivAt.comp
    (f := fun y : Valuation S => (y,(β:ℝ))) v (hasFDerivAt_prodMk_left v (β:ℝ))
  simp only [Function.comp_def,he] at hh
  rw [jacobian,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,hh.fderiv]
  exact inactive_matrix hi (v,(β:ℝ)) j

theorem block_orientation (T : ReducedTree S) (k : S) (β : Sensitivity) (v : Valuation S) :
    orientationDet (blockTree T k) β (v ∘ Subtype.val) =
      minorValue (jacobian T β v) (component T.support k) := by
  rw [orientationDet,← LinearMap.det_toMatrix',map_sub,LinearMap.toMatrix'_one]
  change (1 - jacobian (blockTree T k) β (v ∘ Subtype.val)).det = _
  rw [block_jacobian,minorValue]
  congr 1
  apply Matrix.ext
  intro i j
  have h : i.val = j.val ↔ i = j := Subtype.val_injective.eq_iff
  change (1 : Matrix _ _ ℝ) i j - (jacobian T β v) i.val j.val =
    (1 : Matrix S S ℝ) i.val j.val - (jacobian T β v) i.val j.val
  rw [Matrix.one_apply,Matrix.one_apply]
  by_cases he : i = j
  · rw [ite_eq_left he,ite_eq_left (h.mpr he)]
  rw [ite_eq_right he,ite_eq_right (mt h.mp he)]

theorem block_actual {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) (k : S) :
    realEval (extract a p β v) (minorPolynomial a (v,β) (component H k)) =
      (orientationDet (blockTree ⟨H,p⟩ k) β (v ∘ Subtype.val) : ℂ) := by
  rw [block_orientation,minor_actual a hv]

theorem zero_sensitivity {w : Plane S} (hb : w.2 = 0) (s : Finset S) :
    minorPolynomial a w s = 1 := by
  have he : forms a w = 0 := by
    apply Matrix.ext
    intro i j
    simp [forms,coefficient,hb]
  rw [minorPolynomial,polynomial,he,sub_zero,Matrix.det_one,map_one]

/-- At every base with distinct denominators, even at sensitivity zero,
any nonconstant block determinant is irreducible. -/
theorem nonconstant_irreducible {w : Plane S} (hd : Distinct H w) (k : S)
    (hn : ¬∃ z, minorPolynomial a w (component H k) = MvPolynomial.C z) :
    Irreducible (minorPolynomial a w (component H k)) := by
  by_cases hb : w.2 = 0
  · exact (hn ⟨1,(zero_sensitivity a hb _).trans (map_one MvPolynomial.C).symm⟩).elim
  apply block_irreducible a hb hd
  by_contra! h
  exact hn ((constant_iff a hb hd k).mpr h)

theorem determinant_null (w : Plane S) :
    volume {x | determinant a (w,x) = 0} = 0 := by
  refine measure_mono_null ?_ (proper_real_null (polynomial_neq_zero a w))
  intro x hx
  exact (eval_polynomial a (w,x)).trans (Complex.ofReal_eq_zero.mpr hx)

theorem determinant_singular {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) :
    determinant a ((v,β),extract a p β v) = 0 ↔ ¬ RegularAt ⟨H,p⟩ β v := by
  rw [determinant_actual a hv,← determinant_eq,← state_regular,not_ne_iff]

def TestPasses (q : Plane S → MvPolynomial (Free a) ℂ) (p : Parameters H) : Prop :=
  ∀ (β : Sensitivity) (v : Valuation S), IsSVE ⟨H,p⟩ β v → ¬ RegularAt ⟨H,p⟩ β v →
    realEval (extract a p β v) (q (v,β)) ≠ 0

private theorem pass_of_avoid (q : Plane S → MvPolynomial (Free a) ℂ)
    (p : Parameters H)
    (h : p ∉ exceptional a {x | determinant a x = 0 ∧ realEval x.2 (q x.1) = 0}) :
    TestPasses a q p := by
  intro β v hv hs hz
  exact h ⟨((v,β),extract a p β v),⟨(determinant_singular a hv).mpr hs,hz⟩,
    recover_extract a hv⟩

theorem fixed_test (q : Plane S → MvPolynomial (Free a) ℂ)
    (hc : Continuous (fun x : Chart a => realEval x.2 (q x.1)))
    (hr : ∀ᵐ w, IsRelPrime (polynomial a w) (q w)) (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, TestPasses a q (table m π) :=
  (continuous_test q hc hr).fixed (pass_of_avoid a q) m

theorem joint_test (q : Plane S → MvPolynomial (Free a) ℂ)
    (hc : Continuous (fun x : Chart a => realEval x.2 (q x.1)))
    (hr : ∀ᵐ w, IsRelPrime (polynomial a w) (q w)) :
    Generically (TestPasses a q) :=
  (continuous_test q hc hr).joint (pass_of_avoid a q)

/-- Denominators in distinct components are compared as well. A
principal cofactor of the full determinant need only be nonzero under
connected competition. Every block conclusion holds for every choice
of omitted menu in every class. -/
def Nondegenerate (T : ReducedTree S) : Prop :=
  ∀ (β : Sensitivity) (v : Valuation S), IsSVE T β v → ¬ RegularAt T β v →
    0 < (β : ℝ) ∧
    Function.Injective (fun ω : Menu T.support => logitDenom β v ω.val) ∧
    (GraphConnected T.support → ∀ i, Active T.support i →
      minorValue (jacobian T β v) (Finset.univ.erase i) ≠ 0) ∧
    ∀ (a : Omitted T.support) (k : S),
      (∃ i ∈ component T.support k, Active T.support i) →
      Irreducible (minorPolynomial a (v,β) (component T.support k))

theorem nondegenerate_of_avoid (p : Parameters H) (h : p ∉ exceptional a (bad a)) :
    Nondegenerate ⟨H,p⟩ := by
  intro β v hv hs
  have hb := singular_pos hv hs
  have hp : passes a ((v,β),extract a p β v) := by
    by_contra hn
    exact h ⟨_,⟨(determinant_singular a hv).mpr hs,hn⟩,recover_extract a hv⟩
  refine ⟨hb,hp.1,?_,fun b _ hn => block_irreducible b hb.ne' hp.1 hn⟩
  intro hc i hi
  rw [← response_actual a hv]
  exact hp.2 i hc hi

theorem fixed_nondegenerate (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, Nondegenerate ⟨H,table m π⟩ :=
  (bad_negligible (chooseOmitted H)).fixed (nondegenerate_of_avoid _) m

theorem joint_nondegenerate (H : MenuSupport S) :
    Generically (fun p : Parameters H => Nondegenerate ⟨H,p⟩) :=
  (bad_negligible (chooseOmitted H)).joint (nondegenerate_of_avoid _)

end CQL.BlockDeterminants
