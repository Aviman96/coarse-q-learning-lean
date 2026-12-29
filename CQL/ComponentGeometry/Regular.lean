module

public import CQL.ComponentGeometry.Homotopy
public import CQL.Equilibrium.ContinuationFiber

/-!
# The local regularity conditions in B.1(i)

December 24, lines 2741–2747, 2755–2760 and 2876–2882. The sign
is that of the valuation derivative of v − g. A regular fiber may
occur even inside the chosen exceptional set for hyperbolicity.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Direct Degree Regularity Regularity.Continuation
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}

/-- Only this zero is required to be regular. -/
theorem regular_index {v : Valuation S} (hv : IsSVE T β v) (hr : RegularAt T β v) :
    (fderiv ℝ (Regularity.residual T β) v).det ≠ 0 ∧
    equilibriumIndex T β v =
      if 0 < (fderiv ℝ (Regularity.residual T β) v).det then 1 else -1 := by
  have he : (fderiv ℝ (Regularity.residual T β) v).det = orientationDet T β v :=
    residual_jac T β v
  rw [he]
  exact ⟨orientation_ne T β hr,regular_rule T β hv hr⟩

theorem regular_sign_sum (hr : Regular T β) :
    ∑ p ∈ (finite_all_fibers T β).toFinset,
      (if 0 < (fderiv ℝ (Regularity.residual T β) p).det then (1 : ℤ) else -1) = 1 := by
  refine Eq.trans ?_ (ambient T β).2.2
  refine Finset.sum_congr rfl fun p hp => ?_
  have hv : IsSVE T β p := (finite_all_fibers T β).mem_toFinset.mp hp
  exact (regular_index hv (hr p hv)).2.symm

/-- One fixed collection of disjoint neighborhoods and analytic maps
exhausts the nearby fibers, including one-sided continuation at zero. -/
def Exhaustion (T : ReducedTree S) (β : Sensitivity) : Prop :=
  ∃ (g : ↥(sveSet T β) → ℝ → Valuation S) (V : Valuation S → Set (Valuation S)),
    (∀ i, g i (β : ℝ) = i) ∧ (∀ p, p ∈ V p ∧ IsOpen (V p)) ∧
    (sveSet T β).PairwiseDisjoint V ∧
    ∀ᶠ γ : Sensitivity in 𝓝 β, (∀ i, AnalyticAt ℝ (g i) (γ : ℝ)) ∧
      (∀ i : ↥(sveSet T β), V i ∩ sveSet T γ = {g i (γ : ℝ)}) ∧
      Function.Injective (fun i => g i (γ : ℝ)) ∧
      range (fun i => g i (γ : ℝ)) = sveSet T γ ∧ Regular T γ ∧
      (sveSet T γ).ncard = (sveSet T β).ncard

theorem exhaustion (hr : Regular T β) : Exhaustion T β := by
  obtain ⟨_,g,V,hg,hV,hd,h⟩ := parameter_continuation (T.parameters,β) hr
  let f (t : ℝ) := ((T.parameters.mass,T.parameters.payoff),t)
  refine ⟨fun i t => g i (f t),V,hg,hV,hd,?_⟩
  have hc : Continuous (fun t : Sensitivity => (T.parameters,t)) :=
    continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto β).eventually h] with γ hγ
  obtain ⟨ha,hv,hi,he,hr',_,hn⟩ := hγ
  exact ⟨fun i => (ha i).comp (f := f) (analyticAt_const.prod analyticAt_id),hv,hi,he,hr',hn⟩

end CQL.ComponentGeometry
