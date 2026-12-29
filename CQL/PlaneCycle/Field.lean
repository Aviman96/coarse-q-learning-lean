module

public import CQL.PlaneCycle.Eventual
public import CQL.Quotient.NonlinearSource
public import CQL.Examples.RobustTree

/-!
# An exact reduced solution with a unique source

The solution may start outside the open square. A quadratic
repelling neighborhood at the source excludes that point from
the entire omega-limit set. Only an eventual compact trap is used.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ}

def PlanarOrbit (θ : Θ) (β : Sensitivity) (p : ℝ → ℝ × ℝ) : Prop :=
  ∃ η : ℝ → ℝ × ℝ, ∃ T > (0:ℝ), IsIntegralCurveOn η (fun _ => θ.field β) univ ∧
    Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ range η ⊆ Square ∧
    realTimeLimits p = range η

structure SourceData (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop where
  equilibrium : IsSVE θ.tree β V
  unique : ∀ W, IsSVE θ.tree β W → W = V
  positive : ∀ z ∈ complexCharacteristicRoots
    (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re

theorem SourceData.only (h : SourceData θ β V) {q : ℝ × ℝ} (hz : θ.field β q = 0) :
    q = shares β V := by
  have he := (θ.field_eq_zero_iff β q).mp hz
  rw [h.unique _ (θ.sve_of_zero hz)] at he
  exact he.symm

theorem SourceData.plane_limit (h : SourceData θ β V)
    (hf : AnalyticOnNhd ℝ (θ.field β) Square)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (hne : p 0 ≠ shares β V)
    (hc : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ Square ∧ ∀ᶠ t in atTop, p t ∈ K) :
    PlanarOrbit θ β p := by
  obtain ⟨K,hK,hs,hm⟩ := hc
  obtain ⟨R⟩ := PlanarSource.repeller_of_source (θ.zero_of_sve h.equilibrium)
    (hf _ (shares_mem β V)).differentiableAt h.positive
  have hr : ∀ x ∈ realTimeLimits p, θ.field β x ≠ 0 := by
    intro x hx hz
    exact R.not_mem_limits hp hne (h.only hz ▸ hx)
  obtain ⟨η,T,hT,hd,hper,hn,he⟩ := PlanarLimit.eventually_periodic_limit
    (fun x hx => (hf x (hs hx)).contDiffAt) hK hp hm hr
  have hu : realTimeLimits p ⊆ K := realTimeLimits_subset hK.isClosed hm
  exact ⟨η,T,hT,fun t _ => (hd t).hasDerivWithinAt,hper,hn,he ▸ hu.trans hs,he⟩

end CQL.Cycling.Robust
