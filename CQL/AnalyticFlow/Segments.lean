module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Finite solution segments and the autonomous flow

All solutions are constrained to the specified domain. Signed times permit
backward motion, including concatenations where the two time increments
have opposite signs. Uniqueness is used on the overlap in that case.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state `y` is attained from `x` at time `t` along an actual
solution in `D` on the whole closed interval between zero and `t`. -/
def Reaches (D : Set E) (F : E → E) (x : E) (t : ℝ) (y : E) : Prop :=
  ∃ γ : ℝ → E, γ 0 = x ∧ γ t = y ∧ MapsTo γ (uIcc 0 t) D ∧
    IsIntegralCurveOn γ (fun _ => F) (uIcc 0 t)

/-- Natural domain of existence, including the zero-time slice. -/
def domain (D : Set E) (F : E → E) : Set (E × ℝ) :=
  {z | ∃ y, Reaches D F z.1 z.2 y}

/-- The solution value on `domain D F`. Outside that set the value has no
dynamical meaning. -/
def flow (D : Set E) (F : E → E) (z : E × ℝ) : E :=
  Classical.epsilon (Reaches D F z.1 z.2)

variable {D : Set E} {F : E → E} {x y z : E} {s t a b : ℝ} {γ η : ℝ → E}

theorem Reaches.zero (F : E → E) (hx : x ∈ D) : Reaches D F x 0 x := by
  refine ⟨fun _ => x, rfl, rfl, fun _ _ => hx, ?_⟩
  rw [uIcc_self]
  intro u _
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr .singleton

theorem Reaches.mem_domain (h : Reaches D F x t y) : (x, t) ∈ domain D F := ⟨y, h⟩

theorem Reaches.start (h : Reaches D F x t y) : x ∈ D := by
  obtain ⟨_, rfl, _, hm, _⟩ := h
  exact hm left_mem_uIcc

theorem Reaches.finish (h : Reaches D F x t y) : y ∈ D := by
  obtain ⟨_, _, rfl, hm, _⟩ := h
  exact hm right_mem_uIcc

theorem reaches_flow {p : E × ℝ} (h : p ∈ domain D F) : Reaches D F p.1 p.2 (flow D F p) :=
  Classical.epsilon_spec h

theorem domain_mono_time (h : (x, t) ∈ domain D F) (hs : s ∈ uIcc 0 t) :
    (x, s) ∈ domain D F := by
  obtain ⟨_, γ, hγ, _, hm, hd⟩ := h
  have hh := uIcc_subset_uIcc_left hs
  exact ⟨γ s, γ, hγ, rfl, hm.mono_left hh, hd.mono hh⟩

/-- Translation of a segment of an autonomous trajectory to initial time zero. -/
theorem reaches_of_curve (hm : MapsTo γ (uIcc a b) D)
    (hd : IsIntegralCurveOn γ (fun _ => F) (uIcc a b)) : Reaches D F (γ a) (b - a) (γ b) := by
  have hs : MapsTo (fun t => t + a) (uIcc 0 (b - a)) (uIcc a b) := by
    intro t ht
    rcases mem_uIcc.mp ht with h | h
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  refine ⟨γ ∘ (· + a), by simp, by simp, hm.comp hs, ?_⟩
  intro t ht
  simpa only [one_smul, Function.comp_apply] using (hd (t + a) (hs ht)).scomp t
    ((hasDerivAt_id' t).add_const a).hasDerivWithinAt hs

variable [CompleteSpace E]

/-- Only the compact images of the two curves need a common Lipschitz bound. -/
theorem eqOn_of_curve (hF : AnalyticOnNhd ℝ F D)
    (hm : MapsTo γ (uIcc a b) D) (hd : IsIntegralCurveOn γ (fun _ => F) (uIcc a b))
    (hn : MapsTo η (uIcc a b) D) (he : IsIntegralCurveOn η (fun _ => F) (uIcc a b))
    (ha : γ a = η a) : EqOn γ η (uIcc a b) := by
  let K := γ '' uIcc a b ∪ η '' uIcc a b
  have hk : IsCompact K := (isCompact_uIcc.image_of_continuousOn hd.continuousOn).union
    (isCompact_uIcc.image_of_continuousOn he.continuousOn)
  have hs : K ⊆ D := union_subset hm.image_subset hn.image_subset
  have hl : LocallyLipschitzOn K F := by
    intro q hq
    obtain ⟨L, U, hu, hl⟩ := (hF q (hs hq)).contDiffAt (n := 1) |>.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hu, hl⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  have hγ : MapsTo γ (uIcc a b) K := fun _ h => Or.inl (mem_image_of_mem _ h)
  have hη : MapsTo η (uIcc a b) K := fun _ h => Or.inr (mem_image_of_mem _ h)
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hd he hγ hη ⊢
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K)
      (fun _ _ => hL) hd.continuousOn
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht => hγ (Ico_subset_Icc_self ht))
      he.continuousOn (fun t ht => (he t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht => hη (Ico_subset_Icc_self ht)) ha
  · rw [uIcc_of_ge hba] at hd he hγ hη ⊢
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => K)
      (fun _ _ => hL) hd.continuousOn
      (fun t ht => (hd t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ ht => hγ (Ioc_subset_Icc_self ht))
      he.continuousOn (fun t ht => (he t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ ht => hη (Ioc_subset_Icc_self ht)) ha

theorem Reaches.unique (h : Reaches D F x t y) (hF : AnalyticOnNhd ℝ F D)
    (h' : Reaches D F x t z) : y = z := by
  obtain ⟨γ, hγ, rfl, hm, hd⟩ := h
  obtain ⟨η, hη, rfl, hn, he⟩ := h'
  exact eqOn_of_curve hF hm hd hn he (hγ.trans hη.symm) right_mem_uIcc

theorem Reaches.flow_eq (h : Reaches D F x t y) (hF : AnalyticOnNhd ℝ F D) :
    flow D F (x, t) = y :=
  (reaches_flow h.mem_domain).unique hF h

theorem flow_zero (hF : AnalyticOnNhd ℝ F D) (hx : x ∈ D) : flow D F (x, 0) = x :=
  (Reaches.zero F hx).flow_eq hF

theorem eqOn_flow (hF : AnalyticOnNhd ℝ F D)
    (hm : MapsTo γ (uIcc 0 t) D) (hd : IsIntegralCurveOn γ (fun _ => F) (uIcc 0 t)) :
    EqOn (fun s => flow D F (γ 0, s)) γ (uIcc 0 t) := by
  intro s hs
  have hh := uIcc_subset_uIcc_left hs
  exact Reaches.flow_eq ⟨γ, rfl, rfl, hm.mono_left hh, hd.mono hh⟩ hF

omit [CompleteSpace E] in
private theorem deriv_on_closed {A : Set ℝ} (hc : IsClosed A) (he : EqOn η γ A)
    (hd : IsIntegralCurveOn γ (fun _ => F) A) (u : ℝ) :
    HasDerivWithinAt η (F (η u)) A u := by
  by_cases hu : u ∈ A
  · rw [he hu]
    exact (hd u hu).congr_of_mem (fun _ h => he h) hu
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (.of_notMem_closure (by rwa [hc.closure_eq]))

/-- Concatenation is valid even if the second piece retraces part or all
of the first one. -/
theorem Reaches.add (h : Reaches D F x s y) (hF : AnalyticOnNhd ℝ F D)
    (h' : Reaches D F y t z) : Reaches D F x (s + t) z := by
  obtain ⟨γ, hγ, hγs, hm, hd⟩ := h
  obtain ⟨η, hη, hηt, hn, he⟩ := h'
  let ψ := η ∘ (· - s)
  have hp : MapsTo (fun u => u - s) (uIcc s (s + t)) (uIcc 0 t) := by
    intro u hu
    rcases mem_uIcc.mp hu with h | h
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  have hψ : MapsTo ψ (uIcc s (s + t)) D := hn.comp hp
  have hdψ : IsIntegralCurveOn ψ (fun _ => F) (uIcc s (s + t)) := by
    intro u hu
    simpa only [ψ, one_smul, Function.comp_apply] using (he (u - s) (hp hu)).scomp u
      ((hasDerivAt_id' u).sub_const s).hasDerivWithinAt hp
  have heq : γ s = ψ s := by simp [ψ, hγs, hη]
  classical
  let ξ (u : ℝ) := if u ∈ uIcc 0 s then γ u else ψ u
  have hleft : EqOn ξ γ (uIcc 0 s) := fun _ h => ite_eq_left h
  have hright : EqOn ξ ψ (uIcc s (s + t)) := by
    intro u hu
    by_cases h : u ∈ uIcc 0 s
    · have h₁ := uIcc_subset_uIcc right_mem_uIcc h
      have h₂ := uIcc_subset_uIcc_left hu
      exact (hleft h).trans (eqOn_of_curve hF (hm.mono_left h₁) (hd.mono h₁)
        (hψ.mono_left h₂) (hdψ.mono h₂) heq right_mem_uIcc)
    · exact ite_eq_right h
  refine ⟨ξ, (hleft left_mem_uIcc).trans hγ, ?_, ?_, ?_⟩
  · rw [hright right_mem_uIcc]
    simp [ψ, hηt]
  · intro u hu
    rcases uIcc_subset_uIcc_union_uIcc (b := s) hu with h | h
    · rw [hleft h]
      exact hm h
    · rw [hright h]
      exact hψ h
  · intro u _
    exact ((deriv_on_closed isClosed_uIcc hleft hd u).union
      (deriv_on_closed isClosed_uIcc hright hdψ u)).mono uIcc_subset_uIcc_union_uIcc

/-- Composition law wherever the successive segments exist in the domain. -/
theorem flow_add (hF : AnalyticOnNhd ℝ F D) (hs : (x, s) ∈ domain D F)
    (ht : (flow D F (x, s), t) ∈ domain D F) :
    (x, s + t) ∈ domain D F ∧ flow D F (x, s + t) = flow D F (flow D F (x, s), t) :=
  let h := (reaches_flow hs).add hF (reaches_flow ht)
  ⟨h.mem_domain, h.flow_eq hF⟩

end CQL.AnalyticFlow
