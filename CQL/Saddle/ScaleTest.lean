module

public import CQL.Saddle.Diagonal
public import CQL.Folds.Embedding

/-!
# A simultaneous test in the original residual

The matrix acted on by row scales is exactly the state derivative of
the changed residual. The test is imposed wherever that matrix is
singular at a zero of the residual.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}

theorem residual_matrix {g : Assessment S} (x : Plane S) (hg : DifferentiableAt ℝ g x)
    (c l : Valuation S) :
    stateMatrix (Folds.residual g c l) x = matrixRows (stateMatrix g) (x,l) := by
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub
    ((hg.hasFDerivAt.const_mul l).add_const c)
  change HasFDerivAt (Folds.residual g c l) _ x at hh
  ext i j
  unfold stateMatrix
  rw [hh.fderiv]
  change (Pi.single j 1 : S → ℝ) i - l i * fderiv ℝ g x (Pi.single j 1,0) i = _
  simp [matrixRows,Matrix.one_apply,Pi.single_apply]

def Passes (g : Assessment S) : Prop :=
  ∀ x, g x = 0 → stateDet g x = 0 → test (stateMatrix g x) ≠ 0

theorem passes_action (h : Depends T)
    (μ : Measure (Valuation S × Valuation S)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, Passes (equation (changePayoff T p.1 p.2)) := by
  filter_upwards [generic_rows h μ] with p hp
  rw [equation_act]
  intro x hx hd
  have ha := (analytic_evaluate T x).differentiableAt
  rw [residual_det x ha] at hd
  rw [residual_matrix x ha]
  apply hp _ _ hd
  refine Prod.ext ?_ rfl
  change x.1 - p.2 * evaluate T x = p.1
  have he : x.1 = p.2 * evaluate T x + p.1 := sub_eq_zero.mp hx
  exact sub_eq_iff_eq_add'.mpr he

theorem test_continuous_state :
    Continuous (fun x : Parameters H × Plane S => test (stateMatrix (equation ⟨H,x.1⟩) x.2)) := by
  let G (z : Raw H × Plane S) := stateMatrix (fun u => ambientEquation (z.1,u)) z.2
  let e (x : Parameters H × Plane S) := (data x.1,x.2)
  have hc : Continuous e := (data_continuous.comp continuous_fst).prodMk continuous_snd
  have he : Continuous ((fun z => test (G z)) ∘ e) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h := analytic_ambientEquation x.1 x.2
    have hg : AnalyticAt ℝ (fun z => test (G z)) (e x) := by
      apply test_analytic
      intro i j
      let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact (L.analyticAt _).comp (analytic_slice h (Pi.single j 1, (0:ℝ)))
    exact hg.continuousAt.comp hc.continuousAt
  have hG (x : Parameters H × Plane S) :
      G (e x) = stateMatrix (equation ⟨H,x.1⟩) x.2 := by rw [← slice_eq]
  simpa only [Function.comp_def,hG] using he

end CQL.Saddle
