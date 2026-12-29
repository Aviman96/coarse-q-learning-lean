module

public import CQL.Hopf.Return
import Mathlib.Tactic.Linarith

/-! # Periodic solutions of the original centered plane system (E.7) -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

/-- All times are in the original visit-count clock. -/
structure Cycle (β : Sensitivity) (q : ℝ → Pair) (P : ℝ) : Prop where
  positive : 0 < P
  periodic : Function.Periodic q P
  nonconstant : ∃ t, q t ≠ q 0
  deriv : ∀ t, HasDerivAt q (planarDrift β (q t)) t
  mem : ∀ t, q t ∈ square
  transverse : ∃ x > 0, q 0 = cut x ∧ crosses β (q 0) ∧ HyperbolicReturn β x P
  noHit : ∀ t ∈ Ioo 0 P, q t ∉ ray

def path (s : ℝ) (Y : ℝ → ℝ) (T : ℝ ≃o ℝ) (t : ℝ) :=
  point s (direction (T.symm t)) (Y (T.symm t))

def tempo (s : ℝ) (Y : ℝ → ℝ) (t : ℝ) := speed s (direction t) (Y t)

variable {s : ℝ} {Y : ℝ → ℝ} {T : ℝ ≃o ℝ}

theorem Branch.band_mem (hy : Branch s Y) (t : ℝ) : Y t ∈ band :=
  Ioo_subset_Icc_self (hy.mem t)

theorem Branch.tempo_periodic (hy : Branch s Y) : Function.Periodic (tempo s Y) turn := by
  intro t
  rw [tempo,hy.periodic,direction_period]
  rfl

theorem path_mem (s : ℝ) (Y : ℝ → ℝ) (T : ℝ ≃o ℝ) (t : ℝ) :
    point s (direction t) (Y t) ∈ range (path s Y T) :=
  ⟨T t,by simp [path]⟩

namespace Small

variable (h : Small s)
include h

theorem cycle {A : ℝ → ℝ → ℝ} (hA : Solutions s A) (hy : Branch s Y)
    (heq : EqOn Y (A (Y 0)) (Ici 0)) (ht : Clock (tempo s Y) T) :
    Cycle (beta s) (path s Y T) (T turn) := by
  have he : A (Y 0) turn = Y 0 := by
    rw [← heq (show turn ∈ Ici (0:ℝ) from turn_pos.le)]
    simpa using hy.periodic 0
  have ht' : arrival s A (Y 0) = T turn := by
    refine h.arrival_clock hA (fun x hx => ?_) ht.zero
    rw [hA.velocity_eq (hy.band_mem 0) hx.1,← heq hx.1]
    exact ht.deriv x
  have hi : path s Y T 0 = cut (offset s (Y 0)) := by
    rw [path,ht.symm_zero,direction_zero,point_axis]
  have noHit (t) (htime : t ∈ Ioo 0 (T turn)) : path s Y T t ∉ ray := by
    have hturn : T.symm t ∈ Ioo 0 turn :=
      ⟨ht.symm_zero ▸ T.symm.strictMono htime.1,by simpa using T.symm.strictMono htime.2⟩
    exact fun hq => direction_ne hturn ((h.ray_iff (direction_unit _) (hy.band_mem _)).mp hq)
  refine ⟨ht.pos turn_pos,?_,?_,?_,fun _ => (h.frame (direction_unit _) (hy.band_mem _)).interior,
    ⟨_,h.offset_pos (hy.band_mem _),hi,?_,?_⟩,noHit⟩
  · intro t
    rw [path,ht.shift hy.tempo_periodic,direction_period,hy.periodic]
    rfl
  · obtain ⟨t,htt⟩ := nonempty_Ioo.mpr (ht.pos turn_pos)
    refine ⟨t,fun het => noHit t htt ?_⟩
    rw [het,hi]
    exact ⟨_,h.offset_pos (hy.band_mem _),rfl⟩
  · intro t
    rw [← hasDerivWithinAt_univ]
    exact h.physical_deriv (Y := Y) (T := T) (fun u _ => ht.inverse u) (mapsTo_univ _ _)
      (fun x _ => hy.band_mem x) (fun x _ => (hy.deriv x).hasDerivWithinAt) t (mem_univ t)
  · rw [hi]
    exact h.crosses_axis (hy.band_mem _)
  · rw [← ht']
    exact h.hyperbolic_return hA (hy.mem _) he

theorem cycle_exists : ∃ Y T, Branch s Y ∧ Clock (tempo s Y) T ∧
    Cycle (beta s) (path s Y T) (T turn) := by
  obtain ⟨A,hA⟩ := h.angular_solution
  obtain ⟨Y,hy,heq⟩ := h.branch hA
  have hc : Continuous (tempo s Y) := speed_continuous h hy.cont hy.band_mem
  obtain ⟨T,ht⟩ := clock_exists _ hc fun t =>
    let f := h.frame (direction_unit t) (hy.band_mem t)
    ⟨f.slow,f.fast⟩
  exact ⟨Y,T,hy,ht,h.cycle hA hy heq ht⟩

end Small
end CQL.Cycling.Hopf
