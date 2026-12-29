module

public import CQL.Monodromy.Multipliers
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A phase-independent normal Floquet calculation

For any positive period of a planar solution, the whole time map
is analytic near every lifted phase. Its derivative has the three
specified discrepancy multipliers, with algebraic multiplicity.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Monodromy
open Real Set Filter
open scoped Topology ContDiff
variable {β : Sensitivity} {u v : JointChart} {t P : ℝ}

open AnalyticFlow
variable {q : ℝ → ℝ × ℝ}

structure PhysicalReturn (β : Sensitivity) (u : JointChart) (P : ℝ) : Prop where
  positive : 0 < P
  actual : chartState u ∈ sufficientStateDomain Classes ∧ chartCoordinates (chartState u) = u ∧
    chartVelocity (sufficientDrift baseTree β (chartState u)) = chartDrift β u
  fixed : timeMap β P u = u
  segment : ∀ᶠ z in 𝓝 u, Reaches admissible (chartDrift β) z P (timeMap β P z) ∧
    (timeMap β P z).2 = exp (-P) • z.2
  analytic : AnalyticAt ℝ (timeMap β P) u
  derivative : HasFDerivAt (timeMap β P) (fderiv ℝ (timeMap β P) u) u
  lower : ∀ w : JointChart, (tangent β P u w).2 = normal P w.2
  induced : ∃! N : Module.End ℝ Normal, ∀ w : JointChart, (tangent β P u w).2 = N w.2
  transverse : complexCharacteristicRoots (normal P) = Multiset.replicate 3 (exp (-P) : ℂ)
  stable : 0 < exp (-P) ∧ exp (-P) < 1
  spectrum : complexCharacteristicRoots (tangent β P u) =
    complexCharacteristicRoots (planeBlock (tangent β P u)) + Multiset.replicate 3 (exp (-P) : ℂ)

theorem physical (hP : 0 < P) (hr : Reaches admissible (chartDrift β) u P u) :
    PhysicalReturn β u P := by
  obtain ⟨hf,hs⟩ := normal_map hr
  have ha := analytic_timeMap hr
  exact ⟨hP,chart_actual β hr.start,hf,hs,ha,ha.differentiableAt.hasFDerivAt,
    lower_block hr,quotient_unique hr,normal_roots _,⟨exp_pos _,exp_lt_one_iff.mpr
      (neg_lt_zero.mpr hP)⟩,full_roots hr⟩

theorem phase_return (hP : 0 < P) (hp : Function.Periodic q P)
    (hm : ∀ t, q t ∈ chartDomain) (hd : ∀ t, HasDerivAt q (planarDrift β (q t)) t)
    (s : ℝ) : PhysicalReturn β (q s,0) P := by
  let γ : ℝ → JointChart := fun t => (q t,0)
  have he (t : ℝ) : chartDrift β (γ t) = (planarDrift β (q t),0) := by
    refine Prod.ext ?_ (by change -(0 : Normal) = 0; exact neg_zero)
    simp only [γ,chartDrift,chartState,add_zero,planePoint_valuation (hm t),planarDrift]
  have hc : IsIntegralCurveOn γ (fun _ => chartDrift β) (uIcc s (s+P)) := by
    intro t _
    change HasDerivWithinAt γ (chartDrift β (γ t)) _ _
    rw [he]
    exact ((hd t).prodMk (hasDerivAt_const _ (0 : Normal))).hasDerivWithinAt
  have hh := reaches_of_curve (D := admissible) (fun t _ => hm t) hc
  apply physical hP
  simpa only [γ,add_sub_cancel_left,hp s] using hh

end CQL.Cycling.Monodromy
