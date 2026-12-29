module

public import CQL.Folds.ResidualAction
public import CQL.Folds.GenericMap

/-!
# Continuity of the singularity test over the model

The sensitivity ranges over the real line. The input parameters here
are points of the original space, including the relative simplex.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def ambientEquation (x : Raw H × Plane S) : Valuation S := x.2.1 - ambient x

theorem analytic_ambientEquation (p : Parameters H) (x : Plane S) :
    AnalyticAt ℝ ambientEquation (data p,x) :=
  (analyticAt_fst.comp analyticAt_snd).sub (analytic_ambient p x)

theorem slice_eq (p : Parameters H) :
    (fun x => ambientEquation (data p,x)) = equation ⟨H,p⟩ := by
  funext x
  rw [ambientEquation,ambient_eq]
  rfl

theorem test_continuous :
    Continuous (fun x : Parameters H × Plane S =>
      (equation ⟨H,x.1⟩ x.2,stateDet (equation ⟨H,x.1⟩) x.2,
        foldJacobian (equation ⟨H,x.1⟩) x.2)) := by
  let A := ambientEquation (H := H)
  let G (x : Raw H × Plane S) :=
    (A x,stateDet (fun y => A (x.1,y)) x.2,foldJacobian (fun y => A (x.1,y)) x.2)
  let e (x : Parameters H × Plane S) := (data x.1,x.2)
  have hc : Continuous e := (data_continuous.comp continuous_fst).prodMk continuous_snd
  have he : Continuous (G ∘ e) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h := analytic_ambientEquation x.1 x.2
    have hg : AnalyticAt ℝ G (e x) := h.prod ((state_parameters h).prod (fold_parameters h))
    exact hg.continuousAt.comp hc.continuousAt
  have hG (x : Parameters H × Plane S) : G (e x) =
      (equation ⟨H,x.1⟩ x.2,stateDet (equation ⟨H,x.1⟩) x.2,
        foldJacobian (equation ⟨H,x.1⟩) x.2) := by
    rw [← slice_eq]
  simpa only [Function.comp_def,hG] using he

end CQL.Folds
