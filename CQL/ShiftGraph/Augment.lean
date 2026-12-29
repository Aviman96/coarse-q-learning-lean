module

public import CQL.ShiftGraph.Derivative
public import CQL.ShiftGraph.Payoff

/-!
# Linear coordinates of the two vector-valued residuals

A fixed linear observation of a derivative is the derivative of
the corresponding scalar observation. Using this fact twice keeps
all matrix entries in the same expression language.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem observe_sum (L : Valuation S →L[ℝ] ℝ) (x : Valuation S) :
    L x = ∑ i, x i * L (Pi.single i 1) := by
  classical
  calc
    _ = L (∑ i, x i • (Pi.single i 1 : Valuation S)) := by
      congr 1
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    _ = _ := by simp [map_sum,map_smul]

omit [DecidableEq S] in
theorem observe {f : ℝ≥0 → E → Valuation S}
    (h : ∀ i, Form (fun t x => f t x i)) (L : Valuation S →L[ℝ] ℝ) :
    Form (fun t x => L (f t x)) := by
  classical
  have e (t : ℝ≥0) (x : E) := observe_sum L (f t x)
  simp_rw [e]
  exact Form.sum _ fun i _ => (h i).mul (Form.const _)

theorem observe_prod {f : ℝ≥0 → E → F} {g : ℝ≥0 → E → ℝ}
    (h : ∀ L : F →L[ℝ] ℝ, Form (fun t x => L (f t x)))
    (hg : Form g) (L : F × ℝ →L[ℝ] ℝ) :
    Form (fun t x => L (f t x,g t x)) := by
  let A := L.comp (ContinuousLinearMap.inl ℝ F ℝ)
  have he (v : F) (z : ℝ) : L (v,z) = A v + z * L (0,1) := by
    calc
      _ = L ((v,0) + z • ((0,1) : F × ℝ)) := by simp
      _ = _ := by rw [map_add,map_smul]; rfl
  have e (t : ℝ≥0) (x : E) := he (f t x) (g t x)
  simp_rw [e]
  exact (h A).add (hg.mul (Form.const _))

theorem determinant_form [FiniteDimensional ℝ F]
    (M : ℝ≥0 → E → F →ₗ[ℝ] F)
    (h : ∀ (L : F →L[ℝ] ℝ) (v : F), Form (fun t x => L (M t x v))) :
    Form (fun t x => LinearMap.det (M t x)) := by
  let b := finBasis ℝ F
  simp_rw [← LinearMap.det_toMatrix b]
  apply Form.det
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact h (b.coord i).toContinuousLinearMap (b j)

theorem observed_direction {f : ℝ≥0 → E → F}
    (h : ∀ L : F →L[ℝ] ℝ, Form (fun t x => L (f t x)))
    (hd : ∀ t, Differentiable ℝ (f t)) (L : F →L[ℝ] ℝ) (v : E) :
    Form (fun t x => L (fderiv ℝ (f t) x v)) := by
  convert (h L).direction v using 1
  funext t x
  have he := L.hasFDerivAt.comp x (hd t x).hasFDerivAt
  simp only [Function.comp_def] at he
  rw [he.fderiv]
  rfl

end CQL.ShiftGraph
