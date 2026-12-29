module

public import CQL.BlockDeterminants.Elimination
public import CQL.Critical.Proper
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Common real zeros over real or complex coefficients

Every coordinate projection omitting a single coordinate has measure
zero and empty interior. The proof also covers polynomials with no
variables and the case in which a polynomial is a nonzero constant.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open MvPolynomial Set MeasureTheory
variable {I K : Type*} [NormedField K] [NormedAlgebra ℝ K]

def realEval (x : I → ℝ) : MvPolynomial I K →+* K :=
  eval (fun i => algebraMap ℝ K (x i))

theorem real_witness {p : MvPolynomial I K} (hp : p ≠ 0) :
    ∃ x : I → ℝ, realEval x p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℝ K))
    (fun _ => Set.infinite_range_of_injective (algebraMap ℝ K).injective)
  intro x hx
  choose y hy using fun i => hx i (mem_univ i)
  rw [map_zero,← funext hy]
  exact h y

theorem constant_nonzero {a : K} (ha : a ≠ 0) (x : I → ℝ) :
    realEval x (C a) ≠ 0 := by simpa [realEval] using ha

theorem no_common_zero [Subsingleton I] {p q : MvPolynomial I K} (h : IsRelPrime p q)
    (x : I → ℝ) (hp : realEval x p = 0) (hq : realEval x q = 0) : False := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    have zero {f : MvPolynomial I K} (hf : realEval x f = 0) : f = 0 := by
      by_contra hn
      obtain ⟨y,hy⟩ := real_witness hn
      exact hy ((Subsingleton.elim x y : x = y) ▸ hf)
    rw [zero hp,zero hq] at h
    exact not_isUnit_zero (h (dvd_refl 0) (dvd_refl 0))
  | inr hi =>
    obtain ⟨i⟩ := hi
    obtain ⟨f,hf,he⟩ := eliminate_coordinate h i
    obtain ⟨y,hy⟩ := real_witness hf
    let z (j : I) := algebraMap ℝ K (x j)
    have hz : (fun j : {k // k ≠ i} => z j.val) =
        fun j => algebraMap ℝ K (y j) := by
      funext j
      exact (j.property (Subsingleton.elim _ _)).elim
    apply hy
    unfold realEval
    rw [← hz]
    exact he z hp hq

variable [Fintype I]

theorem realEval_analytic (p : MvPolynomial I K) (x : I → ℝ) :
    AnalyticAt ℝ (fun y => realEval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [realEval,eval_C]
      exact analyticAt_const
  | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
  | mul_X p i hp =>
      have h : AnalyticAt ℝ (fun y : I → ℝ => realEval y (X i : MvPolynomial I K)) x := by
        let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
        have hh : AnalyticAt ℝ (fun y => L y • (1 : K)) x :=
          (L.analyticAt x).smul analyticAt_const
        simpa only [realEval,eval_X,Algebra.smul_def,mul_one,L,ContinuousLinearMap.proj_apply]
          using hh
      simp only [map_mul]
      exact hp.mul h

theorem proper_real_null {p : MvPolynomial I K} (hp : p ≠ 0) :
    volume {x : I → ℝ | realEval x p = 0} = 0 := by
  obtain ⟨x,hx⟩ := real_witness hp
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℝ (realEval x p)
  let f (z : I → ℝ) := g (realEval z p)
  have ha (z) : AnalyticAt ℝ f z := (g.analyticAt _).comp (realEval_analytic p z)
  have hn : f x ≠ 0 := by
    unfold f
    rw [hg]
    exact norm_ne_zero_iff.mpr hx
  refine measure_mono_null ?_ (ae_iff.mp (Critical.proper_ae volume ha hn))
  intro z hz h
  exact h (show g (realEval z p) = 0 by rw [show realEval z p = 0 from hz,map_zero])

def forget (j : I) (x : I → ℝ) (i : {i // i ≠ j}) : ℝ := x i.val

variable [DecidableEq I]

/-- A stronger form of the coordinate-projection dimension bound in lines 3073–3080. -/
theorem projection_null {p q : MvPolynomial I K} (h : IsRelPrime p q) (j : I) :
    volume (forget j '' {x | realEval x p = 0 ∧ realEval x q = 0}) = 0 := by
  classical
  obtain ⟨f,hf,he⟩ := eliminate_coordinate h j
  refine measure_mono_null ?_ (proper_real_null hf)
  rintro _ ⟨x,⟨hp,hq⟩,rfl⟩
  exact he (fun i => algebraMap ℝ K (x i)) hp hq

theorem projection_empty_interior {p q : MvPolynomial I K} (h : IsRelPrime p q) (j : I) :
    interior (forget j '' {x | realEval x p = 0 ∧ realEval x q = 0}) = ∅ :=
  volume.interior_eq_empty_of_null (projection_null h j)

end CQL.BlockDeterminants
