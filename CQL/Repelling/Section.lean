module

public import CQL.Repelling.Turn
import Mathlib.Analysis.Calculus.MeanValue

/-! # Exact relation between the auxiliary coordinate and the return map -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology

def path (p : Plane) (t : ℝ) := flow univ field (start p,t)
def arc (p : Plane) (t : ℝ) : Plane := (path p t).2.1
def accum (p : Plane) (t : ℝ) := (path p t).2.2

theorem path_start (p : Plane) : path p 0 = start p := flow_zero analytic (mem_univ _)

theorem path_deriv (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field) :
    HasDerivAt (path p) (field (path p t)) t := hasDerivAt_flow isOpen_univ analytic ht

private theorem fixed {t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hd : ∀ r ∈ Icc 0 t, HasDerivAt f 0 r) : f t = f 0 :=
  constant_of_has_deriv_right_zero (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt) t (right_mem_Icc.mpr ht)

theorem parameter (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field)
    (ht' : 0 ≤ t) : (path p t).1 = p.1 := by
  have hd : ∀ r ∈ Icc 0 t, HasDerivAt (fun x => (path p x).1) 0 r := by
    intro r hr
    have h := hasFDerivAt_fst.comp_hasDerivAt r
      (path_deriv p (domain_mono_time ht (Icc_subset_uIcc hr)))
    exact h
  exact (fixed ht' hd).trans (by rw [path_start]; rfl)

theorem arc_deriv (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field)
    (ht' : 0 ≤ t) : HasDerivAt (arc p) (scaled p.1 (arc p t)) t := by
  have h := hasFDerivAt_fst.comp_hasDerivAt t
    (hasFDerivAt_snd.comp_hasDerivAt t (path_deriv p ht))
  change HasDerivAt (arc p) (scaled (path p t).1 (arc p t)) t at h
  rwa [parameter p ht ht'] at h

theorem accum_deriv (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field)
    (ht' : 0 ≤ t) : HasDerivAt (accum p) (reducedDrift p.1 (arc p t)) t := by
  have h := hasFDerivAt_snd.comp_hasDerivAt t
    (hasFDerivAt_snd.comp_hasDerivAt t (path_deriv p ht))
  change HasDerivAt (accum p) (reducedDrift (path p t).1 (arc p t)) t at h
  rwa [parameter p ht ht'] at h

theorem displacement (p : Plane) {t : ℝ} (ht : (start p,t) ∈ domain univ field)
    (ht' : 0 ≤ t) :
    radius p.1 (arc p t) - p.1^2 * accum p t = radius p.1 (p.2,0) := by
  let f (r : ℝ) := radius p.1 (arc p r) - p.1^2 * accum p r
  have hd : ∀ r ∈ Icc 0 t, HasDerivAt f 0 r := by
    intro r hr
    have hu := domain_mono_time ht (Icc_subset_uIcc hr)
    have h := follows p.1 _ _ (arc_deriv p hu hr.1)
    exact (h.sub ((accum_deriv p hu hr.1).const_mul (p.1^2))).congr_deriv (sub_self _)
  exact (fixed ht' hd).trans (by simp only [f,arc,accum,path_start,start,mul_zero,sub_zero])

namespace Section
variable {τ : Plane → ℝ} (h : Section τ)
include h

theorem domain_hits : ∀ᶠ p in 𝓝 base, 0 < τ p ∧ (start p,τ p) ∈ domain univ field ∧
    arc p (τ p) = (endpoint τ p,0) := by
  have hp : 0 < τ base := h.initial.symm ▸ period_pos
  filter_upwards [h.hits,h.regular.continuousAt.eventually (lt_mem_nhds hp)] with p hh ht
  exact ⟨ht,hh.1.mem_domain,Prod.ext rfl hh.2⟩

theorem change_radius : ∀ᶠ p in 𝓝 base,
    radius p.1 (endpoint τ p,0) - p.1^2 * drift τ p = radius p.1 (p.2,0) := by
  filter_upwards [h.domain_hits] with p hp
  rw [← hp.2.2]
  exact displacement p hp.2.1 hp.1.le

end Section
end CQL.Repelling
