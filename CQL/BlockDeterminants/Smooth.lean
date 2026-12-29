module

public import CQL.BlockDeterminants.Derivative
public import CQL.BlockDeterminants.Base

/-!
# Regularity of the coordinate maps

All real sensitivities are allowed in the extended formulas. The
positive masses enter the recovery map, but the determinant itself
is independent of the mass vector in these coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Finset
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem share_analytic (ω : Menu H) (i : S) (w : Plane S) :
    AnalyticAt ℝ (fun z => share z ω.val i) w := by
  by_cases hi : i ∈ ω.val
  · simp only [share,ite_eq_left hi]
    let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (analyticAt_snd.fun_mul ((L.analyticAt _).comp analyticAt_fst)).rexp'.fun_div
      (Z_analytic ω.val w) (Z_pos w ω).ne'
  simp only [share,ite_eq_right hi]
  exact analyticAt_const

theorem weight_analytic (m : PositiveSimplex (Menu H)) (i : S) (ω : Entry H i)
    (w : Plane S) : AnalyticAt ℝ (fun z => weight m z i ω) w := by
  have h (τ : Entry H i) : AnalyticAt ℝ (fun z => m.val τ.val / Z z τ.val.val) w :=
    analyticAt_const.fun_div (Z_analytic _ _) (Z_pos w τ.val).ne'
  exact (h ω).fun_div (Finset.analyticAt_fun_sum _ fun τ _ => h τ) (weight_den_pos m w i).ne'

theorem weight_continuous (i : S) (ω : Entry H i) :
    Continuous (fun z : PositiveSimplex (Menu H) × Plane S => weight z.1 z.2 i ω) := by
  have h (τ : Entry H i) :
      Continuous (fun z : PositiveSimplex (Menu H) × Plane S => z.1.val τ.val / Z z.2 τ.val.val) :=
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).div
      ((continuous_iff_continuousAt.mpr fun w => (Z_analytic τ.val.val w).continuousAt).comp
        continuous_snd) (fun z => (Z_pos z.2 τ.val).ne')
  exact (h ω).div (continuous_finsetSum _ fun τ _ => h τ) fun z => (weight_den_pos _ _ _).ne'

variable (a : Omitted H)

theorem restore_analytic (i : S) (ω : Entry H i) (x : Free a → ℝ) :
    AnalyticAt ℝ (fun z => restoreRow a z i ω) x := by
  let L (e : Free a) : (Free a → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  by_cases h : ω = a i
  · simp only [restoreRow,dite_eq_left h]
    exact (Finset.analyticAt_fun_sum _ fun τ _ => (L ⟨i,τ⟩).analyticAt x).neg
  simp only [restoreRow,dite_eq_right h]
  exact (L ⟨i,⟨ω,h⟩⟩).analyticAt x

theorem recover_differentiable (m : PositiveSimplex (Menu H)) :
    Differentiable ℝ (recover a m) := by
  apply differentiable_pi.mpr
  intro e x
  let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj e.2.val
  let ω : Entry H e.2.val := ⟨e.1,e.2.property⟩
  apply AnalyticAt.differentiableAt
  exact ((L.analyticAt _).comp (analyticAt_fst.comp analyticAt_fst)).fun_add
    (((restore_analytic a _ ω _).comp analyticAt_snd).fun_div
      ((weight_analytic m _ ω _).comp analyticAt_fst) (weight_pos m x.1 _ ω).ne')

theorem recover_continuous :
    Continuous (fun z : PositiveSimplex (Menu H) × Chart a => recover a z.1 z.2) := by
  apply continuous_pi
  intro e
  let ω : Entry H e.2.val := ⟨e.1,e.2.property⟩
  have hR : Continuous (fun x => restoreRow a x e.2.val ω) :=
    continuous_iff_continuousAt.mpr fun _ => (restore_analytic a _ _ _).continuousAt
  exact ((continuous_apply e.2.val).comp (continuous_fst.comp
      (continuous_fst.comp continuous_snd))).add
    ((hR.comp (continuous_snd.comp continuous_snd)).div
      ((weight_continuous _ ω).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (fun z => (weight_pos z.1 z.2.1 _ ω).ne'))

theorem determinant_smooth : ContDiff ℝ 1 (determinant a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => AnalyticAt.contDiffAt ?_
  unfold determinant
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  simp only [Matrix.sub_apply,response,Matrix.of_apply]
  refine analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun ω _ => ?_)
  let L : (Free a → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨σ i,ω⟩
  have h : AnalyticAt ℝ (fun w => coefficient a w (σ i) i ω) x.1 :=
    analyticAt_snd.neg.fun_mul ((share_analytic ω.val.val i _).fun_sub
      (share_analytic (a (σ i)).val i _))
  exact (h.comp analyticAt_fst).fun_mul ((L.analyticAt _).comp analyticAt_snd)

end CQL.BlockDeterminants
