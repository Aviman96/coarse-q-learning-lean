module

public import CQL.BlockDeterminants.Coordinates
import Mathlib.Tactic.Ring

/-!
# The actual valuation derivative in free coordinates

Differentiate the assessment with fixed probabilities and fixed payoffs,
then substitute the deviations. The real sensitivity extension is used
only to give open domains for differentiation of the coordinate maps.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical Regularity Matrix Finset
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def share (w : Plane S) (ω : Finset S) (j : S) :=
  if j ∈ ω then Real.exp (w.2 * w.1 j) / Z w ω else 0

omit [Fintype S] in
theorem share_logit (β : Sensitivity) (v : Valuation S) (ω : Finset S) (j : S) :
    share (v,β) ω j = logit β v ω j := rfl

variable (a : Omitted H)

def coefficient (w : Plane S) (i j : S) (ω : Other a i) :=
  -w.2 * (share w ω.val.val.val j - share w (a i).val.val j)

def response (x : Chart a) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ ω : Other a i, coefficient a x.1 i j ω * x.2 ⟨i,ω⟩

def determinant (x : Chart a) := (1 - response a x).det

theorem response_restored (x : Chart a) (i j : S) :
    response a x i j =
      -x.1.2 * ∑ ω : Entry H i, restoreRow a x.2 i ω * share x.1 ω.val.val j := by
  rw [← split_sum a i]
  simp only [restoreRow_other]
  rw [restoreRow,dite_eq_left rfl,neg_mul _ (share x.1 (a i).val.val j),← sub_eq_neg_add,sum_mul,
    ← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun ω _ => by unfold coefficient; ring

/-- B.9 with the sum taken only over the incidences in the row.
This is the zero extension of R outside the supported row. -/
theorem derivative_deviation {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) (i j : S) :
    fderiv ℝ (assessment ⟨H,p⟩ β) v (Pi.single j 1) i =
      -(β:ℝ) * ∑ ω : Entry H i, deviation ⟨H,p⟩ β v i ω * logit β v ω.val.val j := by
  rw [assessment_partial_eq_centered,entry_sum,← (show v = assessment ⟨H,p⟩ β v from hv)]
  congr 1
  exact sum_congr rfl fun ω _ => by unfold deviation; ring

def jacobian (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :=
  LinearMap.toMatrix' (fderiv ℝ (assessment T β) v).toLinearMap

theorem response_actual {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) :
    response a ((v,β),extract a p β v) = jacobian ⟨H,p⟩ β v := by
  ext i j
  rw [response_restored,jacobian,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,
    derivative_deviation hv]
  simp only [restore_extract a hv,share_logit]

theorem determinant_actual {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) :
    determinant a ((v,β),extract a p β v) = orientationDet ⟨H,p⟩ β v := by
  rw [determinant,response_actual a hv,orientationDet,← LinearMap.det_toMatrix',map_sub,
    LinearMap.toMatrix'_one]
  rfl

theorem determinant_zero (w : Plane S) : determinant a (w,0) = 1 := by
  have he : response a (w,0) = 0 := by ext i j; simp [response]
  rw [determinant,he,sub_zero,det_one]

theorem determinant_separate : Separate (determinant a) := by
  intro x e t
  let M := 1 - response a x
  let u := (1 - response a (write x e 0)) e.1
  let v (k : S) := -coefficient a x.1 e.1 k e.2
  have h (z : ℝ) : 1 - response a (write x e z) = M.updateRow e.1 (u + z • v) := by
    ext i j
    by_cases hi : i = e.1
    · subst i
      have hsum : response a (write x e z) e.1 j =
          response a (write x e 0) e.1 j + coefficient a x.1 e.1 j e.2 * z := by
        have hterm (ω : Other a e.1) :
            coefficient a x.1 e.1 j ω * (write x e z).2 ⟨e.1,ω⟩ =
              coefficient a x.1 e.1 j ω * (write x e 0).2 ⟨e.1,ω⟩ +
                (if ω = e.2 then coefficient a x.1 e.1 j e.2 * z else 0) := by
          by_cases hω : ω = e.2
          · simp [write,hω]
          have hn : (⟨e.1,ω⟩ : Free a) ≠ e := by
            rcases e with ⟨k,τ⟩
            exact fun h => hω (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp [write,hω,hn]
        simp only [response,Matrix.of_apply]
        change (∑ ω, coefficient a x.1 e.1 j ω * (write x e z).2 ⟨e.1,ω⟩) = _
        simp_rw [hterm]
        rw [sum_add_distrib]
        simp [write]
      simp only [Matrix.updateRow_self,Matrix.sub_apply,hsum,u,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,v]
      ring
    simp only [Matrix.updateRow_apply,ite_eq_right hi,M,Matrix.sub_apply]
    congr 1
    apply sum_congr rfl
    intro ω _
    have hn : (⟨i,ω⟩ : Free a) ≠ e := fun h => hi (congrArg Sigma.fst h)
    simp [write,hn]
  simp only [determinant,h,det_updateRow_add,det_updateRow_smul]
  ring

end CQL.BlockDeterminants
