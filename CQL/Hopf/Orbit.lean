module

public import CQL.Hopf.Outcome
public import Mathlib.Algebra.Field.Periodic

/-! # Periodic trajectories and uniqueness of the periodic orbit meeting the tube -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric
open scoped Topology

/-- An arbitrary nonconstant periodic trajectory. There is no assumption on
a section, an angular clock, transversality, stability or a least period. -/
structure PeriodicOrbit (β : Sensitivity) (p : ℝ → Pair) : Prop where
  deriv : ∀ t, HasDerivAt p (planarDrift β (p t)) t
  period : ∃ T > (0:ℝ), Function.Periodic p T
  varies : ∃ t, p t ≠ p 0

variable {β : Sensitivity} {p q : ℝ → Pair} {P : ℝ}

theorem Cycle.orbit (hp : Cycle β p P) : PeriodicOrbit β p :=
  ⟨hp.deriv,⟨P,hp.positive,hp.periodic⟩,hp.nonconstant⟩

namespace PeriodicOrbit

variable (hp : PeriodicOrbit β p)
include hp

theorem continuous : Continuous p :=
  continuous_iff_continuousAt.mpr fun t => (hp.deriv t).continuousAt

theorem compact : IsCompact (range p) := by
  obtain ⟨T,hT,h⟩ := hp.period
  rw [← h.image_Icc hT 0]
  exact isCompact_Icc.image hp.continuous

theorem shifted (a : ℝ) : Planar β (fun t => p (t+a)) :=
  fun t _ => ((hp.deriv (t+a)).comp_add_const t a).hasDerivWithinAt

theorem later (a t : ℝ) : ∃ v ≥ (0:ℝ), p (v+a) = p t := by
  obtain ⟨T,hT,h⟩ := hp.period
  obtain ⟨v,hv,hv'⟩ := h.exists_mem_Ico hT t a
  exact ⟨v-a,sub_nonneg.mpr hv.1,by rw [sub_add_cancel,hv']⟩

theorem same_orbit (hq : PeriodicOrbit β q) {a b : ℝ} (ha : p a ∈ square)
    (he : p a = q b) : range p = range q := by
  let x (t : ℝ) := p (t+a)
  let y (t : ℝ) := q (t+b)
  have hx : x 0 = p a := by simp [x]
  have hy : y 0 = p a := by simp [y,he]
  have hx' : x 0 ∈ square := hx.symm ▸ ha
  have hy' : y 0 ∈ square := hy.symm ▸ ha
  have hu := plane_trajectory (planar_interior (hp.shifted a) hx') (hp.shifted a)
  have hv := plane_trajectory (planar_interior (hq.shifted b) hy') (hq.shifted b)
  obtain ⟨_,_,_,uniq⟩ := exists_unique_sufficient_forward baseTree β (planePoint (p a))
    ((planePoint_admissible_iff _).mpr (square_subset_chartDomain ha))
  have eq := (uniq _ (congrArg planePoint hx) hu).trans (uniq _ (congrArg planePoint hy) hv).symm
  have heq (t) (ht : 0 ≤ t) : p (t+a) = q (t+b) := by
    simpa using congrArg project (eq ht)
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    obtain ⟨v,hv,hv'⟩ := hp.later a t
    exact ⟨v+b,(heq v hv).symm.trans hv'⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨v,hv,hv'⟩ := hq.later b t
    exact ⟨v+a,(heq v hv).trans hv'⟩

end PeriodicOrbit

theorem Small.identify {s : ℝ} (h : Small s) {Y : ℝ → ℝ} {T : ℝ ≃o ℝ}
    (hy : Branch s Y) (hc : Cycle (beta s) (path s Y T) (T turn))
    (hp : PeriodicOrbit (beta s) p) {a : ℝ} (ha : p a ∈ tube s) :
    range p = range (path s Y T) := by
  have h₀ := h.tube_square ha
  suffices hh : p a ∈ range (path s Y T) by
    obtain ⟨b,hb⟩ := hh
    exact hp.same_orbit hc.orbit h₀ hb.symm
  by_contra hn
  have he := (hc.orbit.compact.isClosed.notMem_iff_infDist_pos (range_nonempty _)).mp hn
  obtain ⟨δ,hδ⟩ := h.trapping
  obtain ⟨τ,hτ⟩ := eventually_atTop.mp (h.observe hδ hy T project_cont.continuousOn he)
  obtain ⟨P,hP,hp'⟩ := hp.period
  obtain ⟨n,hn⟩ := exists_lt_nsmul hP τ
  let x (t : ℝ) := p (t+a)
  have hx : x 0 ∈ tube s := by simpa [x] using ha
  have hw := plane_trajectory (planar_interior (hp.shifted a) (h.tube_square hx)) (hp.shifted a)
  have hm := hτ (n • P) hn.le (planePoint ∘ x) hw (h.plane_block hδ hx)
  have heq : x (n • P) = p a := by rw [show x (n • P) = p (n • P+a) from rfl,add_comm,hp'.nsmul n]
  simp only [Function.comp_def,heq,project_planePoint] at hm
  exact lt_irrefl _ hm

end CQL.Cycling.Hopf
