module

public import CQL.Examples.RobustUnique
public import CQL.Examples.CyclingLinearization
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fréchet derivatives for the perturbed AB, BC, C tree

December 24, (E.18)–(E.19) and step 4, lines 5410–5420 and 5484–5497.
The two nonlinear maps are the actual shares and the valuation recovered
from the invariant plane. Their composition in the other order gives
the assessment at every input valuation.
-/

@[expose] public section

noncomputable section

open Set Module

namespace CQL.Cycling.Robust

/-- Derivative of the two choice probabilities at a valuation with shares p. -/
def shareDerivative (β : Sensitivity) (p : ℝ × ℝ) :
    Valuation Classes →L[ℝ] (ℝ × ℝ) :=
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  ((p.1 * (1-p.1)) • ((β : ℝ) • (e 0-e 1))).prod
    ((p.2 * (1-p.2)) • ((β : ℝ) • (e 2-e 1)))

theorem hasFDerivAt_shares (β : Sensitivity) (V : Valuation Classes) :
    HasFDerivAt (shares β) (shareDerivative β (shares β V)) V := by
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  have h (i : Classes) := (Real.hasDerivAt_sigmoid ((β : ℝ) * (V i-V 1))).comp_hasFDerivAt V
    (((e i).hasFDerivAt.sub (e 1).hasFDerivAt).const_mul (β : ℝ))
  exact (h 0).prodMk (h 2)

namespace Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}

def Bq (p : ℝ × ℝ) : ℝ :=
  -(θ.a * (θ.v-θ.w) * θ.Y p.2) / (θ.X p.1 + θ.Y p.2)^2

def Br (p : ℝ × ℝ) : ℝ :=
  θ.b * (θ.v-θ.w) * θ.X p.1 / (θ.X p.1 + θ.Y p.2)^2

def Cr (p : ℝ × ℝ) : ℝ :=
  θ.b * θ.c * (θ.z-θ.t) / (θ.c + θ.b * p.2)^2

theorem hasFDerivAt_B (hp : p ∈ Square) :
    HasFDerivAt (fun x : ℝ × ℝ => θ.B x.1 x.2)
      (θ.Bq p • qProj + θ.Br p • rProj) p := by
  have hx : HasFDerivAt (fun x : ℝ × ℝ => θ.X x.1) (θ.a • (-qProj)) p :=
    (qProj.hasFDerivAt.const_sub (1 : ℝ)).const_mul θ.a
  have hy : HasFDerivAt (fun x : ℝ × ℝ => θ.Y x.2) (θ.b • (-rProj)) p :=
    (rProj.hasFDerivAt.const_sub (1 : ℝ)).const_mul θ.b
  have hd := (add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2)).ne'
  have hn := (hx.const_mul θ.v).add (hy.const_mul θ.w)
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt p (hx.add hy)
  simp only [B, div_eq_mul_inv]
  apply (hn.mul hi).congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  simp [Bq, Br, qProj, rProj]
  field_simp
  ring

theorem hasFDerivAt_C (hp : p ∈ Square) :
    HasFDerivAt (fun x : ℝ × ℝ => θ.C x.2) (θ.Cr p • rProj) p := by
  have hd := (add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)).ne'
  have hn := ((rProj.hasFDerivAt (x := p)).const_mul (θ.b * θ.z)).const_add (θ.c * θ.t)
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt p
    ((rProj.hasFDerivAt.const_mul θ.b).const_add θ.c)
  simp only [C, div_eq_mul_inv]
  apply (hn.mul hi).congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  simp [Cr, rProj]
  field_simp
  ring

def valueDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Valuation Classes :=
  ContinuousLinearMap.pi fun i =>
    ![0, θ.Bq p • qProj + θ.Br p • rProj, θ.Cr p • rProj] i

theorem hasFDerivAt_values (hp : p ∈ Square) :
    HasFDerivAt θ.values (θ.valueDerivative p) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasFDerivAt_const θ.u p
  · exact θ.hasFDerivAt_B hp
  · exact θ.hasFDerivAt_C hp

/-- M from E.2, evaluated on the filtered shares. -/
def focusMatrix (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1 * (1-p.1) * (-θ.Bq p), p.1 * (1-p.1) * (-θ.Br p);
     p.2 * (1-p.2) * (-θ.Bq p), p.2 * (1-p.2) * (θ.Cr p-θ.Br p)]

theorem hasFDerivAt_field (hp : θ.field β p = 0) :
    HasFDerivAt (θ.field β)
      ((shareDerivative β p).comp (θ.valueDerivative p) - ContinuousLinearMap.id ℝ _) p := by
  have hs := hasFDerivAt_shares β (θ.values p)
  rw [(θ.field_eq_zero_iff β p).mp hp] at hs
  exact (hs.comp p (θ.hasFDerivAt_values (θ.mem_of_field_zero hp))).sub (hasFDerivAt_id p)

theorem hasFDerivAt_normalized (β : Sensitivity) (V : Valuation Classes) :
    HasFDerivAt (normalizedDrift θ.tree β)
      ((θ.valueDerivative (shares β V)).comp (shareDerivative β (shares β V)) -
        ContinuousLinearMap.id ℝ _) V := by
  rw [show normalizedDrift θ.tree β = θ.values ∘ (shares β) - id from
    funext fun w => congrArg (· - w) (θ.assessment_eq β w)]
  exact ((θ.hasFDerivAt_values (shares_mem β V)).comp V
    (hasFDerivAt_shares β V)).sub (hasFDerivAt_id V)

theorem field_derivative_apply (hp : θ.field β p = 0) (u : ℝ × ℝ) :
    fderiv ℝ (θ.field β) p u =
      ((β : ℝ) * (θ.focusMatrix p 0 0 * u.1 + θ.focusMatrix p 0 1 * u.2) - u.1,
       (β : ℝ) * (θ.focusMatrix p 1 0 * u.1 + θ.focusMatrix p 1 1 * u.2) - u.2) := by
  rw [(θ.hasFDerivAt_field hp).fderiv]
  apply Prod.ext <;>
    simp [shareDerivative, valueDerivative, focusMatrix, qProj, rProj] <;> ring

/-- In the standard ordered basis the actual planar Jacobian is βM−I. -/
theorem field_derivative_matrix (hp : θ.field β p = 0) :
    LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
      (fderiv ℝ (θ.field β) p).toLinearMap = (β : ℝ) • θ.focusMatrix p - 1 := by
  apply (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)).injective
  rw [Matrix.toLin_toMatrix]
  apply LinearMap.ext
  intro u
  have hm (M : Matrix (Fin 2) (Fin 2) ℝ) :
      Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) M u =
        (M 0 0 * u.1 + M 0 1 * u.2, M 1 0 * u.1 + M 1 1 * u.2) := by
    have e : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    conv_lhs => rw [e]
    exact Matrix.toLin_finTwoProd_apply _ _ _ _ _
  rw [hm, ContinuousLinearMap.coe_coe, θ.field_derivative_apply hp]
  apply Prod.ext <;> simp <;> ring

end Θ

end CQL.Cycling.Robust
