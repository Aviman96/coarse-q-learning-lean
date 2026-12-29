module

public import CQL.PlanarChains.Conclusion
public import CQL.PlaneCycle.Joint
public import CQL.Dynamics.TwoMenuJoint

/-!
# Projecting actual internal chains on compact sets

A continuous map intertwining the forward motions on a compact set
transports internal chains. All intermediate times in every projected
segment are covered. No behavior outside the compact set is prescribed.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem project_chains {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Set X} {Φ : ℝ → X → X} {Ψ : ℝ → Y → Y} {f : X → Y}
    (hk : IsCompact A) (hf : ContinuousOn f A)
    (he : ∀ x ∈ A, ∀ t ≥ (0:ℝ), Ψ t (f x) = f (Φ t x))
    (hc : InternallyChainTransitive Φ A) : InternallyChainTransitive Ψ (f '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ε hε T hT
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨n,hn,z,d,h₀,h₁,hm,hs⟩ := hc x hx y hy δ hd T hT
  refine ⟨n,hn,f ∘ z,d,congrArg f h₀,congrArg f h₁,
    fun i hi => mem_image_of_mem f (hm i hi),?_⟩
  intro i hi
  obtain ⟨ht,hh,hj⟩ := hs i hi
  have ha := hm i hi.le
  have hp := hT.le.trans ht
  refine ⟨ht,?_,?_⟩
  · intro s hg
    rw [Function.comp_apply,he _ ha s hg.1]
    exact mem_image_of_mem f (hh s hg)
  · rw [Function.comp_apply,he _ ha _ hp]
    exact hu _ (hh _ ⟨hp,le_rfl⟩) _ (hm _ hi) hj

end CQL.Cycling.Robust
