module

public import CQL.StableGraph.Recurrence
public import CQL.StableGraph.Uniqueness
public import CQL.StableGraph.Passage
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The local graph in an analytic skew product

The backward step starts at the *future* normal coordinate, and recovers
the present one exactly. Openness of the actual finite-time domain
supplies all negative segments used to realize the recurrence.
-/

@[expose] public section
noncomputable section
namespace CQL.StableGraph

open Set Filter AnalyticFlow
open scoped Topology

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  {D : Set (E × N)} {F : E × N → E × N} {x : E}
  {z w : E × N} {T t : ℝ}

open scoped unitInterval

def advance (T : ℝ) (z : E × N) := (z.1, Real.exp (-T) • z.2)

def backward (D : Set (E × N)) (F : E × N → E × N) (T : ℝ) (z : E × N) : E :=
  (flow D F (advance T z, -T)).1

structure Skew (D : Set (E × N)) (F : E × N → E × N) (x : E) extends Forward D F where
  center : (x,(0:N)) ∈ D
  fixed : F (x,(0:N)) = 0
  normal : ∀ {z w : E × N} {t : ℝ}, Reaches D F z t w → w.2 = Real.exp (-t) • z.2

namespace Skew
variable (h : Skew D F x)
include h

theorem backwards_normal (hr : Reaches D F (advance T z) (-T) w) : w.2 = z.2 := by
  rw [h.normal hr, advance]
  simp only [neg_neg, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

variable [CompleteSpace E] [CompleteSpace N]

theorem backward_eq (hr : Reaches D F z T w) :
    z.1 = backward D F T (w.1,z.2) := by
  have he : advance T (w.1,z.2) = w := Prod.ext rfl (h.normal hr).symm
  rw [backward, he, (reverse hr).flow_eq h.analytic]

theorem unique (hT : 0 < T) (hb : StepAt (backward D F T) x)
    (hz : Converges D F (x,0) z) (hw : Converges D F (x,0) w)
    (he : z.2 = w.2) : z = w := by
  let u (p : E × N) (n : ℕ) := flow D F (p,n*T)
  have hr {p} (hp : p ∈ D) (n : ℕ) : Reaches D F p (n*T) (u p n) :=
    h.run hp (mul_nonneg (Nat.cast_nonneg _) hT.le)
  have hs {p} (hp : p ∈ D) (n : ℕ) :
      (u p n).1 = backward D F T ((u p (n+1)).1,(u p n).2) := by
    apply h.backward_eq
    have hh := h.run (hr hp n).finish hT.le
    have ha := ((hr hp n).add h.analytic hh).flow_eq h.analytic
    have hq : u p (n+1) = flow D F (u p n,T) := by
      unfold u
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ha
    rw [hq]
    exact hh
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  have hx : ∀ n : ℕ, (u z n).2 = (u w n).2 := by
    intro n
    rw [h.normal (hr hz.1 n), h.normal (hr hw.1 n), he]
  obtain ⟨n,hn⟩ := (hb.eventual_eq (u := u z) (v := u w)
    (hz.2.comp ht) (hw.2.comp ht) hx (hs hz.1) (hs hw.1)).exists
  have hp := reverse (hr hz.1 n)
  rw [hn] at hp
  exact hp.unique h.analytic (reverse (hr hw.1 n))

theorem step (T : ℝ)
    (hs : ∀ᶠ y in 𝓝 x, ‖(flow D F ((y,0),-T)).1 - x‖ ≤ (1/2:ℝ) * ‖y - x‖) :
    StepAt (backward D F T) x := by
  have hr := stationary h.center h.fixed (-T)
  have hm : advance T (x,(0:N)) = (x,0) := by simp [advance]
  have ha : AnalyticAt ℝ (advance T) (x,(0:N)) :=
    analyticAt_fst.prod (analyticAt_const.fun_smul analyticAt_snd)
  refine ⟨analyticAt_fst.comp ((h.near_segment hr).1.comp_of_eq ha hm), ?_, ?_⟩
  · rw [backward, hm, hr.flow_eq h.analytic]
  · simpa only [backward, advance, smul_zero] using hs

theorem local_step (T : ℝ) : ∀ᶠ z in 𝓝 (x,(0:N)),
    Reaches D F (backward D F T z,z.2) T (advance T z) := by
  have hr := stationary h.center h.fixed (-T)
  have hc : Tendsto (advance T) (𝓝 (x,(0:N))) (𝓝 (x,0)) := by
    have ha : Continuous (advance T : E × N → E × N) := by unfold advance; fun_prop
    simpa only [show advance T (x,(0:N)) = (x,0) from by simp [advance]] using
      ha.tendsto (x,(0:N))
  filter_upwards [hc.eventually (h.near_segment hr).2] with z hz
  have he : (backward D F T z,z.2) = flow D F (advance T z,-T) :=
    Prod.ext rfl (h.backwards_normal hz).symm
  rw [he]
  simpa only [neg_neg] using reverse hz

theorem local_graph (hT : 0 < T) (hb : StepAt (backward D F T) x) :
    ∃ g : N → E, g 0 = x ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ d in 𝓝 (0:N), Converges D F (x,0) (g d,d) := by
  let a : I := ⟨Real.exp (-T), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT.le)⟩
  have ha : (a:ℝ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
  obtain ⟨g,hg,hg',hp⟩ := hb.sequence a ha (h.local_step T)
  refine ⟨g,hg,hg',?_⟩
  filter_upwards [hp] with d hd
  obtain ⟨q,hq,hlim,hr⟩ := hd
  let u (n : ℕ) := (q n,(a:ℝ)^n • d)
  have hu : Tendsto u atTop (𝓝 (x,0)) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one a.2.1 ha).smul
      (tendsto_const_nhds (x := d))
    rw [zero_smul] at ht
    exact hlim.prodMk_nhds ht
  apply h.sample_limit h.center h.fixed hT (q := u) (by simp [u,hq]) hu
  intro n
  obtain ⟨hm,he⟩ := hr n
  unfold u
  rw [he,pow_succ', mul_smul]
  exact hm

end Skew

end CQL.StableGraph
