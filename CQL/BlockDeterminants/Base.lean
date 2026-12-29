module

public import CQL.BlockDeterminants.Coordinates

/-!
# Denominator coincidences

For distinct supported menus a valuation coordinate in their symmetric
difference has nonzero partial derivative at every nonzero sensitivity.
The same coordinate is available with fixed or variable probabilities.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def Distinct (H : MenuSupport S) (w : Plane S) : Prop :=
  Function.Injective (fun ω : Menu H => Z w ω.val)

omit [DecidableEq S] in
theorem Z_analytic (ω : Finset S) (w : Plane S) :
    AnalyticAt ℝ (fun z => Z z ω) w := by
  apply Finset.analyticAt_fun_sum
  intro i _
  let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (analyticAt_snd.fun_mul ((L.analyticAt _).comp analyticAt_fst)).rexp'

theorem Z_partial (β : Sensitivity) (v : Valuation S) (ω : Finset S) (i : S) :
    fderiv ℝ (fun u => logitDenom β u ω) v (Pi.single i 1) =
      if i ∈ ω then Real.exp ((β:ℝ) * v i) * β else 0 := by
  have hd : HasFDerivAt (fun u => logitDenom β u ω)
      (∑ j ∈ ω, (Real.exp (β * v j) * β) •
        (ContinuousLinearMap.proj j : Valuation S →L[ℝ] ℝ)) v := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    simpa only [smul_smul] using ((hasFDerivAt_apply (𝕜 := ℝ) j v).const_mul (β : ℝ)).exp
  rw [hd.fderiv]
  simp [sum_apply,Pi.single_apply,mul_ite]

theorem difference_partial (β : Sensitivity) (v : Valuation S) {ω τ : Finset S}
    {i : S} (hi : i ∈ ω) (ht : i ∉ τ) :
    fderiv ℝ (fun u => logitDenom β u ω - logitDenom β u τ) v (Pi.single i 1) =
      Real.exp ((β:ℝ) * v i) * β := by
  have hd (σ : Finset S) : DifferentiableAt ℝ (fun u => logitDenom β u σ) v :=
    (Z_analytic σ (v,β)).differentiableAt.comp (f := fun u => (u,(β:ℝ))) v
      (hasFDerivAt_prodMk_left v (β:ℝ)).differentiableAt
  rw [fderiv_fun_sub (hd ω) (hd τ),sub_apply,Z_partial,Z_partial,
    ite_eq_left hi,ite_eq_right ht,sub_zero]

theorem symmetric_difference (β : Sensitivity) (hb : 0 < (β:ℝ)) (v : Valuation S)
    {ω τ : Menu H} (hne : ω ≠ τ) :
    ∃ i : S, ((i ∈ ω.val ∧ i ∉ τ.val) ∨ (i ∈ τ.val ∧ i ∉ ω.val)) ∧
      fderiv ℝ (fun u => logitDenom β u ω.val - logitDenom β u τ.val) v (Pi.single i 1) ≠ 0 := by
  have hd (σ : Finset S) : DifferentiableAt ℝ (fun u => logitDenom β u σ) v :=
    (Z_analytic σ (v,β)).differentiableAt.comp (f := fun u => (u,(β:ℝ))) v
      (hasFDerivAt_prodMk_left v (β:ℝ)).differentiableAt
  by_contra! h
  apply hne
  apply Subtype.ext
  ext i
  constructor
  · intro hi
    by_contra ht
    have hz := h i (Or.inl ⟨hi,ht⟩)
    rw [difference_partial β v hi ht] at hz
    exact (mul_pos (Real.exp_pos _) hb).ne' hz
  · intro ht
    by_contra hi
    have hz := h i (Or.inr ⟨ht,hi⟩)
    rw [fderiv_fun_sub (hd ω.val) (hd τ.val),sub_apply,Z_partial,Z_partial,
      ite_eq_right hi,ite_eq_left ht,zero_sub,neg_eq_zero] at hz
    exact (mul_pos (Real.exp_pos _) hb).ne' hz

theorem plane_haar (S : Type*) [Fintype S] : (volume : Measure (Plane S)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem distinct_ae (H : MenuSupport S) : ∀ᵐ w : Plane S, Distinct H w := by
  have := plane_haar S
  have he (ω τ : Menu H) (hne : ω ≠ τ) :
      ∃ w : Plane S, Z w ω.val - Z w τ.val ≠ 0 := by
    by_contra! hn
    obtain ⟨i,_,hi⟩ := symmetric_difference 1 (by simp) 0 hne
    have hz : (fun u : Valuation S => logitDenom 1 u ω.val - logitDenom 1 u τ.val) =
        fun _ => 0 := funext fun u => hn (u,1)
    rw [hz,fderiv_const_apply] at hi
    exact hi rfl
  change ∀ᵐ w : Plane S, ∀ ⦃ω τ : Menu H⦄, Z w ω.val = Z w τ.val → ω = τ
  refine ae_all_iff.mpr fun ω => ae_all_iff.mpr fun τ => ?_
  by_cases hn : ω = τ
  · exact .of_forall fun _ _ => hn
  obtain ⟨w,hw⟩ := he ω τ hn
  filter_upwards [proper_ae volume
    (fun z => (Z_analytic ω.val z).fun_sub (Z_analytic τ.val z)) hw] with z hz
  exact fun h => (hz (sub_eq_zero.mpr h)).elim

theorem base_ae (H : MenuSupport S) : ∀ᵐ w : Plane S, w.2 ≠ 0 ∧ Distinct H w := by
  have := plane_haar S
  filter_upwards [distinct_ae H,proper_ae volume (f := Prod.snd) (fun _ => analyticAt_snd)
    (show ((0,1) : Plane S).2 ≠ 0 from one_ne_zero)] with w hw hn
  exact ⟨hn,hw⟩

end CQL.BlockDeterminants
