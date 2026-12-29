module

public import CQL.Critical.Left
public import CQL.Folds.RegularProjection

/-!
# Height derivatives at a singular point

The full derivative of the residual is onto. Its kernel is horizontal
when the state determinant vanishes. The response to a row scale is
therefore the response to a shift times the assessment in that row.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {ι : Type*} [Fintype ι] {g : Assessment ι} {x : Plane ι} {c l : ι → ℝ}

theorem horizontal {H : Assessment ι} (ha : AnalyticAt ℝ H x)
    (hd : stateDet H x = 0) (hj : foldJacobian H x ≠ 0)
    (u : Plane ι) (hu : fderiv ℝ H x u = 0) : u.2 = 0 := by
  by_contra hn
  have hs : Surjective (fderiv ℝ (foldMap H) x).toLinearMap := (onto_iff _).mpr hj
  have he : ∀ w, (fderiv ℝ (foldMap H) x w).1 = fderiv ℝ H x w := by
    have hh := ha.differentiableAt.hasFDerivAt.prodMk
      (analyticAt_stateDet ha).differentiableAt.hasFDerivAt
    change HasFDerivAt (foldMap H) _ x at hh
    rw [hh.fderiv]
    intro w
    rfl
  have hsur : Surjective ((fderiv ℝ H x).toLinearMap.comp (LinearMap.inl ℝ (ι → ℝ) ℝ)) := by
    intro w
    obtain ⟨z,hz⟩ := hs (w,0)
    have h₀ : fderiv ℝ H x z = w := (he z).symm.trans (congrArg Prod.fst hz)
    let t := z.2 / u.2
    have hz' : ((z.1 - t • u.1), (0:ℝ)) = z - t • u := by
      refine Prod.ext rfl ?_
      change 0 = z.2 - t * u.2
      rw [show t * u.2 = z.2 from div_mul_cancel₀ _ hn,sub_self]
    refine ⟨z.1 - t • u.1,?_⟩
    change fderiv ℝ H x (z.1 - t • u.1,0) = w
    rw [hz',map_sub,map_smul,h₀,hu,smul_zero,sub_zero]
  exact (onto_iff _).mp hsur hd

abbrev Action (ι : Type*) := (ι → ℝ) × (ι → ℝ)

def Responds (g : Assessment ι) (p : Action ι) (x : Plane ι)
    (R : Action ι →L[ℝ] Plane ι) : Prop :=
  ∀ d, fderiv ℝ (residual g p.1 p.2) x (R d) = d.1 + d.2 * g x

variable [DecidableEq ι] {i : ι} {p : Action ι} {R : Action ι →L[ℝ] Plane ι}

theorem Responds.shift (h : Responds g p x R) (hg : DifferentiableAt ℝ g x)
    (hd : stateDet (residual g p.1 p.2) x = 0)
    (hr : rowsDet (stateMatrix g) (write (x,p.2) i 0) ≠ 0) :
    (R (Pi.single i 1,0)).2 ≠ 0 := by
  intro hn
  let d : Action ι := (Pi.single i 1,0)
  have he : ((R d).1,(0:ℝ)) = R d := Prod.ext rfl hn.symm
  apply shift_outside hg hd hr (R d).1
  change fderiv ℝ (residual g p.1 p.2) x ((R d).1,0) = _
  rw [he,h]
  simp [d]

theorem Responds.scale (h : Responds g p x R) (hg : ∀ y, AnalyticAt ℝ g y)
    (hd : stateDet (residual g p.1 p.2) x = 0)
    (hj : foldJacobian (residual g p.1 p.2) x ≠ 0) (i : ι) :
    (R (0,Pi.single i 1)).2 = g x i * (R (Pi.single i 1,0)).2 := by
  apply sub_eq_zero.mp
  apply horizontal (analytic_residual hg p.1 p.2 x) hd hj
    (R (0,Pi.single i 1) - g x i • R (Pi.single i 1,0))
  rw [map_sub,map_smul,h,h]
  ext k
  by_cases hk : k = i
  · subst k
    simp
  simp [hk]

end CQL.Critical
