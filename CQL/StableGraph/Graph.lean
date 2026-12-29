module

public import CQL.StableGraph.Tail
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The global convergence set over its actual open projection

Move a converging state forward into the local graph. Pull back just
that finite segment, for all nearby discrepancies. Uniqueness patches
these analytic charts even if the global projection has a boundary.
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

def AnalyticGraph (K : Set (E × N)) (x : E) : Prop :=
  ∃ (U : Set N) (g : N → E), IsOpen U ∧ 0 ∈ U ∧ g 0 = x ∧ AnalyticOnNhd ℝ g U ∧
    ∀ z, z ∈ K ↔ z.2 ∈ U ∧ z.1 = g z.2

theorem AnalyticGraph.plane {K : Set (E × N)} (h : AnalyticGraph K x) :
    K ∩ {z | z.2 = 0} = {(x,0)} := by
  obtain ⟨U,g,_,hu,hg,_,hk⟩ := h
  ext ⟨y,d⟩
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, hk, Prod.mk.injEq]
  by_cases hd : d = 0 <;> simp [hd,hu,hg]

namespace Skew
variable [CompleteSpace E] [CompleteSpace N] (h : Skew D F x)
include h

theorem pullback (hT : 0 < T) (hb : StepAt (backward D F T) x)
    (hz : Converges D F (x,0) z) :
    ∃ k : N → E, AnalyticAt ℝ k z.2 ∧
      ∀ᶠ d in 𝓝 z.2, Converges D F (x,0) (k d,d) := by
  obtain ⟨g,_,ha,hg⟩ := h.local_graph hT hb
  have ht : Tendsto (fun t : ℝ => Real.exp (-t) • z.2) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul
      (tendsto_const_nhds (x := z.2))
  obtain ⟨t,ht₀,hnear,han⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (hg.eventually_nhds.and ha.eventually_analyticAt))).exists
  let r (d : N) := Real.exp (-t) • d
  let p (d : N) := (g (r d),r d)
  have hr : AnalyticAt ℝ r z.2 := analyticAt_const.fun_smul analyticAt_id
  have hp : AnalyticAt ℝ p z.2 := (han.comp_of_eq hr rfl).prod hr
  have hx := h.run hz.1 ht₀
  have hq : p z.2 = flow D F (z,t) :=
    h.unique hT hb hnear.self_of_nhds (h.translate hx hz) (h.normal hx).symm
  have hy : Reaches D F (p z.2) (-t) z := by rw [hq]; exact reverse hx
  obtain ⟨ha',he⟩ := h.near_segment hy
  let k := fun d => flow D F (p d,-t)
  refine ⟨fun d => (k d).1, analyticAt_fst.comp (ha'.comp hp), ?_⟩
  have hg_at : ∀ᶠ d in 𝓝 (r z.2), Converges D F (x,0) (g d,d) := hnear
  filter_upwards [hp.continuousAt.eventually he, hr.continuousAt.eventually hg_at] with d hd hd'
  have hn : (k d).2 = d := h.backwards_normal (z := (g (r d),d)) hd
  have heq : ((k d).1,d) = k d := Prod.ext rfl hn.symm
  rw [heq]
  exact h.translate hd hd'

theorem graph (hT : 0 < T) (hb : StepAt (backward D F T) x) :
    AnalyticGraph {z | Converges D F (x,0) z} x := by
  let U := {d : N | ∃ y : E, Converges D F (x,0) (y,d)}
  let g (d : N) := Classical.epsilon (fun y : E => Converges D F (x,0) (y,d))
  have hs {d : N} (hd : d ∈ U) : Converges D F (x,0) (g d,d) := Classical.epsilon_spec hd
  have he {d : N} {y : E} (hy : Converges D F (x,0) (y,d)) : g d = y :=
    congrArg Prod.fst (h.unique hT hb (hs ⟨y,hy⟩) hy rfl)
  have hlocal (d : N) (hd : d ∈ U) : U ∈ 𝓝 d ∧ AnalyticAt ℝ g d := by
    obtain ⟨k,hk,hc⟩ := h.pullback hT hb (hs hd)
    exact ⟨hc.mono (fun a ha => ⟨k a,ha⟩), hk.congr (hc.mono (fun _ ha => (he ha).symm))⟩
  have hz := h.constant_limit h.center h.fixed
  refine ⟨U,g,isOpen_iff_mem_nhds.mpr (fun d hd => (hlocal d hd).1), ⟨x,hz⟩, he hz,
    fun d hd => (hlocal d hd).2, ?_⟩
  rintro ⟨y,d⟩
  exact ⟨fun hq => ⟨⟨y,hq⟩,(he hq).symm⟩, fun hq => by
    have hh : y = g d := hq.2
    rw [hh]
    exact hs hq.1⟩

end Skew

end CQL.StableGraph
