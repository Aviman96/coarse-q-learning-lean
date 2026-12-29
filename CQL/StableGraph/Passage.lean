module

public import CQL.AnalyticFlow.Finite
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Forward convergence and finite analytic transport

Negative travel is used only along segments known to exist. An open
tube around a stationary segment controls all times between samples.
-/

@[expose] public section
noncomputable section
namespace CQL.StableGraph

open Set Filter AnalyticFlow
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {F : E → E} {x y z p : E} {s t T : ℝ}

theorem reverse (h : Reaches D F x t y) : Reaches D F y (-t) x := by
  obtain ⟨γ,hx,hy,hm,hd⟩ := h
  rw [← hx, ← hy, ← zero_sub]
  rw [uIcc_comm] at hd hm
  exact reaches_of_curve hm hd

structure Forward (D : Set E) (F : E → E) : Prop where
  opens : IsOpen D
  analytic : AnalyticOnNhd ℝ F D
  exists_for : ∀ {x : E}, x ∈ D → ∀ {t : ℝ}, 0 ≤ t → (x,t) ∈ domain D F

def Converges (D : Set E) (F : E → E) (p x : E) : Prop :=
  x ∈ D ∧ Tendsto (fun t => flow D F (x,t)) atTop (𝓝 p)

theorem stationary (hp : p ∈ D) (hf : F p = 0) (t : ℝ) : Reaches D F p t p := by
  refine ⟨fun _ => p, rfl, rfl, fun _ _ => hp, fun s _ => ?_⟩
  change HasDerivWithinAt (fun _ => p) (F p) _ _
  rw [hf]
  exact (hasDerivAt_const s p).hasDerivWithinAt

namespace Forward
variable (h : Forward D F)
include h

theorem run (hx : x ∈ D) (ht : 0 ≤ t) : Reaches D F x t (flow D F (x,t)) :=
  reaches_flow (h.exists_for hx ht)

variable [CompleteSpace E]

theorem translate (hr : Reaches D F x t y) (hx : Converges D F p x) : Converges D F p y := by
  refine ⟨hr.finish, ?_⟩
  have ht : Tendsto (fun s : ℝ => s + t) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  apply (hx.2.comp ht).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [Function.comp_apply, add_comm]
  exact (hr.add h.analytic (h.run hr.finish hs)).flow_eq h.analytic

theorem constant_limit (hp : p ∈ D) (hf : F p = 0) : Converges D F p p := by
  refine ⟨hp, tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)⟩
  exact ((stationary hp hf t).flow_eq h.analytic).symm

theorem near_segment (hr : Reaches D F x t y) :
    AnalyticAt ℝ (fun z => flow D F (z,t)) x ∧
    ∀ᶠ z in 𝓝 x, Reaches D F z t (flow D F (z,t)) := by
  have hc : AnalyticAt ℝ (fun z : E => (z,t)) x := analyticAt_id.prod analyticAt_const
  refine ⟨(analyticOnNhd_flow h.opens h.analytic _ hr.mem_domain).comp_of_eq hc rfl, ?_⟩
  filter_upwards [hc.continuousAt.eventually
    ((isOpen_domain h.opens h.analytic).eventually_mem hr.mem_domain)] with z hz
  exact reaches_flow hz

theorem uniform_segment (hp : p ∈ D) (hf : F p = 0) (T : ℝ) {U : Set E}
    (ho : IsOpen U) (hu : p ∈ U) :
    ∀ᶠ x in 𝓝 p, ∀ s ∈ Icc 0 T, flow D F (x,s) ∈ U := by
  let G := {w : E × ℝ | w ∈ domain D F ∧ flow D F w ∈ U}
  have hg : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hc := (analyticOnNhd_flow h.opens h.analytic w hw.1).continuousAt
    filter_upwards [(isOpen_domain h.opens h.analytic).eventually_mem hw.1,
      hc.eventually (ho.eventually_mem hw.2)] with z hz hn
    exact ⟨hz,hn⟩
  have hh : ({p} : Set E) ×ˢ Icc 0 T ⊆ G := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    change z = p at hz
    subst z
    have hr := stationary hp hf t
    refine ⟨hr.mem_domain,?_⟩
    rw [hr.flow_eq h.analytic]
    exact hu
  obtain ⟨W,V,hw,_,hW,hV,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hg hh
  filter_upwards [hw.eventually_mem (hW (mem_singleton _))] with z hz s hs
  exact (hsub (show (z,s) ∈ W ×ˢ V from ⟨hz,hV hs⟩)).2

theorem sample_limit (hp : p ∈ D) (hf : F p = 0) (hT : 0 < T)
    {q : ℕ → E} (hx : q 0 = x) (hlim : Tendsto q atTop (𝓝 p))
    (hr : ∀ n : ℕ, Reaches D F (q n) T (q (n+1))) : Converges D F p x := by
  have hd : x ∈ D := hx ▸ (hr 0).start
  have hn (n : ℕ) : Reaches D F x (n*T) (q n) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, hx]; exact Reaches.zero F hd
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ih.add h.analytic (hr n)
  refine ⟨hd, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hlim.eventually (h.uniform_segment hp hf T
    Metric.isOpen_ball (Metric.mem_ball_self hε)))
  filter_upwards [eventually_ge_atTop ((m:ℝ)*T)] with t ht
  let n := ⌊t/T⌋₊
  have ht₀ := (mul_nonneg (Nat.cast_nonneg m) hT.le).trans ht
  have hm' : m ≤ n := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  have hlo : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht₀ hT.le))
  have hhi : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  have hs : t - n*T ∈ Icc 0 T := ⟨sub_nonneg.mpr hlo, by linarith⟩
  have he := ((hn n).add h.analytic (h.run (hn n).finish hs.1)).flow_eq h.analytic
  rw [add_sub_cancel] at he
  rw [he]
  exact hm n hm' _ hs

end Forward

end CQL.StableGraph
