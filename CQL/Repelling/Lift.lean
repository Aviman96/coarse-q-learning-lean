module

public import CQL.Repelling.Branch
public import CQL.PeriodRegion.Orbit
public import CQL.Examples.BalancedOrbit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transverse section in the manuscript's gap coordinates -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

def gap (ε : ℝ) (z : Plane) := gapField z - ε • z
def line (x : ℝ) : Plane := (x,7*x/16)
def height (z : Plane) := -z.1/3+16*z.2/21
def trace (p : Plane) (t : ℝ) := fromScaled p.1 (arc p t)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem analytic_gap (ε : ℝ) : AnalyticOnNhd ℝ (gap ε) univ := by
  intro p _
  unfold gap gapField g1 g2 g3
  fun_prop (disch := positivity)

theorem line_iff (z : Plane) : height z = 0 ↔ z = line z.1 := by
  simp only [height,line,Prod.ext_iff,true_and]
  constructor <;> intro h <;> linarith

theorem on_line (s r : ℝ) : fromScaled s (r,0) = line (s*r) := by
  refine Prod.ext rfl ?_
  simp only [line,fromScaled,back]
  ring

theorem height_from (s : ℝ) (z : Plane) : height (fromScaled s z) = s*z.2 := by
  unfold height fromScaled back
  dsimp only
  ring

theorem trace_start (p : Plane) : trace p 0 = line (p.1*p.2) := by
  rw [trace,arc,path_start]
  exact on_line _ _

theorem trace_deriv (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field)
    (ht' : 0 ≤ t) : HasDerivAt (trace p) (gap (p.1^2) (trace p t)) t := by
  have hd := arc_deriv p ht ht'
  have a := hasFDerivAt_fst.comp_hasDerivAt t hd
  have b := hasFDerivAt_snd.comp_hasDerivAt t hd
  rw [gap,trace,← scaled_identity]
  exact (a.const_mul p.1).prodMk ((((a.const_mul 7).add (b.const_mul 21)).div_const 16).const_mul p.1)

theorem reaches_trace (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field)
    (ht' : 0 ≤ t) :
    Reaches univ (gap (p.1^2)) (line (p.1*p.2)) t (trace p t) := by
  refine ⟨trace p,trace_start p,rfl,mapsTo_univ _ _,fun q hq => ?_⟩
  exact (trace_deriv p (domain_mono_time ht hq) ((uIcc_of_le ht') ▸ hq : q ∈ Icc 0 t).1).hasDerivWithinAt

theorem crossing_near :
    ∀ᶠ p in 𝓝 base, 0 < (scaled p.1 (p.2,0)).2 := by
  have ha : AnalyticAt ℝ (fun p : Plane => (scaled p.1 (p.2,0)).2) base :=
    analyticAt_snd.comp ((analytic_scaled (start base)).comp (analytic_start base))
  apply ha.continuousAt.eventually
  apply lt_mem_nhds
  change 0 < (scaled 0 (r₀,0)).2
  rw [scaled_zero]
  exact mul_pos (by norm_num) r₀_pos

theorem gap_crossing :
    ∀ᶠ p in 𝓝 base, 0 < p.1 → 0 < height (gap (p.1^2) (line (p.1*p.2))) := by
  filter_upwards [crossing_near] with p hp hs
  rw [← on_line,gap,← scaled_identity,height_from]
  exact mul_pos hs hp

namespace Section
variable {τ : Plane → ℝ} (h : Section τ)
include h

theorem true_hit : ∀ᶠ p in 𝓝 base, 0 < τ p ∧
    Reaches univ (gap (p.1^2)) (line (p.1*p.2)) (τ p) (line (p.1*endpoint τ p)) := by
  filter_upwards [h.domain_hits] with p hp
  have he : trace p (τ p) = line (p.1*endpoint τ p) := by rw [trace,hp.2.2,on_line]
  exact ⟨hp.1,he ▸ reaches_trace p hp.2.1 hp.1.le⟩

end Section
end CQL.Repelling
