module

public import CQL.FoldIndex.Matching
public import CQL.FoldIndex.Families

/-!
# A test along a single admissible parameter path

A possible perturbation of menu probabilities or payoffs will be
specified as a path of actual trees at the fixed initial sensitivity.
The family used for the analytic test is their fixed-sensitivity residual.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

def along (P : ℝ → ReducedTree S) (β : Sensitivity) (y : Plane S) :=
  equation (P y.2) (y.1,(β:ℝ))

theorem analytic_along (p : ℝ → Parameters H) (q : Plane S)
    (ha : AnalyticAt ℝ (data ∘ p) q.2) (β : Sensitivity) :
    AnalyticAt ℝ (along (fun t => ⟨H,p t⟩) β) q := by
  have he : along (fun t => (⟨H,p t⟩ : ReducedTree S)) β =
      fun y : Plane S => y.1 - ambient (data (p y.2),(y.1,(β:ℝ))) := by
    funext y
    rw [ambient_eq]
    rfl
  rw [he]
  exact analyticAt_fst.sub ((analytic_ambient (p q.2) (q.1,(β:ℝ))).comp
    (f := fun y : Plane S => (data (p y.2),(y.1,(β:ℝ))))
    ((ha.comp analyticAt_snd).prod (analyticAt_fst.prod analyticAt_const)))

theorem no_persistence (h : MorseGraph T) (hv : IsSVE T β v) (hn : ¬ RegularAt T β v)
    {K : Plane S → Valuation S} (ha : AnalyticAt ℝ K (v,(β:ℝ)))
    (hh : ∀ w, K (w,(β:ℝ)) = equation T (w,(β:ℝ)))
    (ht : ∀ t, K (v,t) = equation T (v,t)) :
    ¬ Persists K (v,(β:ℝ)) := by
  obtain ⟨g,x,hg⟩ := (h.fold β v hv hn).1
  exact match_removes hg (analytic_equation T _) ((equation_iff T β v).mpr hv)
    (not_ne_iff.mp (mt (state_regular T β v).mp hn)) ha (.of_forall hh) (.of_forall ht)

theorem path_test (h : MorseGraph T) (hv : IsSVE T β v) (hn : ¬ RegularAt T β v)
    (P : ℝ → ReducedTree S) (h₀ : P β = T)
    (ha : AnalyticAt ℝ (along P β) (v,(β:ℝ)))
    (he : ∀ t, evaluate (P t) (v,(β:ℝ)) = evaluate T (v,t)) :
    ¬ (∀ U ∈ 𝓝 v, ∀ᶠ t in 𝓝 (β:ℝ), ∃ w ∈ U, IsSVE (P t) β w) := by
  have hh (w) : along P β (w,(β:ℝ)) = equation T (w,(β:ℝ)) := by
    simp only [along,h₀]
  have ht (t) : along P β (v,t) = equation T (v,t) := by
    change v - evaluate (P t) (v,(β:ℝ)) = v - evaluate T (v,t)
    rw [he]
  intro hc
  apply no_persistence h hv hn ha hh ht
  intro U hu
  filter_upwards [hc U hu] with t hs
  obtain ⟨w,hw,h'⟩ := hs
  exact ⟨w,hw,(equation_iff _ _ _).mpr h'⟩

end CQL.FoldIndex
