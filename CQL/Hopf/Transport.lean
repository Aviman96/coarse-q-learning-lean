module

public import CQL.Hopf.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Exact trajectory identities between the lift, (E.3) and (E.7) -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

variable {I : Set ℝ} {β : Sensitivity} {p : ℝ → Pair} {s : ℝ}

theorem plane_deriv {t : ℝ} {v : Pair} (h : HasDerivWithinAt p v I t) :
    HasDerivWithinAt (planePoint ∘ p) (planeVelocity v) I t := by
  have hq : HasDerivWithinAt (fun u => (p u).1) v.1 I t :=
    by have h' := hasFDerivAt_fst.comp_hasDerivWithinAt t h; exact h'
  have hr : HasDerivWithinAt (fun u => (p u).2) v.2 I t :=
    by have h' := hasFDerivAt_snd.comp_hasDerivWithinAt t h; exact h'
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · exact hq.div_const 3
    · exact (((hq.const_sub 2).sub hr).div_const 3)
    · exact (hr.const_add 1).div_const 3
  · apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivWithinAt_const _ _ _
    · exact (hr.sub hq).div_const 3
    · exact (hr.sub_const (1/2)).div_const 2

theorem plane_trajectory (hm : MapsTo p I square)
    (hd : IsIntegralCurveOn p (fun _ => planarDrift β) I) :
    IsSufficientTrajectoryOn baseTree β (planePoint ∘ p) I := by
  refine ⟨fun _ ht => (planePoint_admissible_iff _).mpr (square_subset_chartDomain (hm ht)),?_⟩
  intro t ht
  exact (plane_deriv (hd _ ht)).congr_deriv
    (sufficientDrift_planePoint β (square_subset_chartDomain (hm ht))).symm

theorem project_deriv {t : ℝ} {w : ℝ → State} {v : State}
    (h : HasDerivWithinAt w v I t) :
    HasDerivWithinAt (project ∘ w) (projectLinear v) I t := by
  have hx : HasDerivWithinAt (fun u => (w u).1) v.1 I t :=
    by have h' := hasFDerivAt_fst.comp_hasDerivWithinAt _ h; exact h'
  have hd := hasDerivWithinAt_pi.mp hx
  exact ((hd 0).const_mul 3).prodMk (((hd 2).const_mul 3).sub_const 1)

theorem project_trajectory {w : ℝ → State} (hw : IsSufficientTrajectoryOn baseTree β w I)
    (he : MapsTo w I plane) :
    IsIntegralCurveOn (project ∘ w) (fun _ => planarDrift β) I := by
  intro t ht
  refine (project_deriv (hw.2 t ht)).congr_deriv ?_
  rw [projectLinear_sufficientDrift β (hw.1 ht)]
  have hp := planePoint_valuation (project_mem_chartDomain (hw.1 ht))
  rw [planePoint_project (he ht)] at hp
  rw [hp]
  rfl

theorem chart_deriv {t : ℝ} {e : ℝ → ErrorVector} {v : Pair} {b : ErrorVector}
    (hp : HasDerivWithinAt p v I t) (he : HasDerivWithinAt e b I t) :
    HasDerivWithinAt (fun q => chartState (p q,e q)) (planeVelocity v + (0,b)) I t := by
  have hd : HasDerivWithinAt (fun q => ((0:ErrorVector),e q)) (0,b) I t :=
    (hasDerivWithinAt_const _ _ _).prodMk he
  have eq : (fun q => chartState (p q,e q)) = (planePoint ∘ p) +
      (fun q => ((0:ErrorVector),e q)) := by
    funext q
    exact Prod.ext (by simp [chartState]) rfl
  rw [eq]
  exact (plane_deriv hp).add hd

theorem assemble_drift (β : Sensitivity) (u : JointChart) :
    planeVelocity (chartDrift β u).1 + (0,(chartDrift β u).2) =
      sufficientDrift baseTree β (chartState u) := by
  simp only [sufficientDrift, baseTree, propensity_eq, rewardMass_eq,chartDrift]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    dsimp [planeVelocity,chartState,planePoint] <;> ring

theorem Small.to_physical {z : ℝ → Lift} (h : Small s)
    (hm : ∀ t ∈ I, (z t).1 ∈ annulus)
    (hd : IsIntegralCurveOn z (fun _ => lifted s) I) :
    IsSufficientTrajectoryOn baseTree (beta s) (state s ∘ z) I := by
  refine ⟨fun _ ht => (chartState_admissible _).mpr
    (square_subset_chartDomain (h.2 _ (hm _ ht)).interior),?_⟩
  intro t ht
  have hx : HasDerivWithinAt (fun u => (z u).1) (lifted s (z t)).1 I t :=
    by have h' := hasFDerivAt_fst.comp_hasDerivWithinAt _ (hd t ht); exact h'
  have he : HasDerivWithinAt (fun u => (z u).2) (-(z t).2) I t :=
    by have h' := hasFDerivAt_snd.comp_hasDerivWithinAt _ (hd t ht); exact h'
  have hn : HasDerivWithinAt (fun u => (z u).1.1)
      (angularSpeed s (z t) • spin (z t).1.1) I t := by have h' := hasFDerivAt_fst.comp_hasDerivWithinAt _ hx; exact h'
  have hr : HasDerivWithinAt (fun u => (z u).1.2) (radialSpeed s (z t)) I t :=
    by have h' := hasFDerivAt_snd.comp_hasDerivWithinAt _ hx; exact h'
  have hp := (point_deriv s hn hr).congr_deriv (h.projected_motion (hm t ht) (z t).2)
  exact (chart_deriv hp he).congr_deriv (assemble_drift (beta s) (coords s (z t)))

theorem Small.state_mem {z : Lift} (h : Small s) (hz : z.1 ∈ annulus) :
    state s z ∈ sufficientStateDomain Classes :=
  (chartState_admissible _).mpr (square_subset_chartDomain (h.2 _ hz).interior)

end CQL.Cycling.Hopf
