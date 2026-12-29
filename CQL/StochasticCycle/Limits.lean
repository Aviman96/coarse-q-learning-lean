module

public import CQL.StochasticCycle.Projection

/-!
# Lifting the classified limit set back to observation coordinates

All four coordinate descriptions refer to one observation sequence.
The inverse acts on the entire nonconstant periodic solution.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter MeasureTheory Probability
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {S : Type i} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {y : ℕ → Valuation S × Valuation S}

structure GridSelection (θ : Θ) (U : ReducedTree S) (e : S ≃ Classes)
    (β : Sensitivity) (y : ℕ → Valuation S × Valuation S) : Prop where
  active : GridCycle U β y
  original : GridCycle θ.tree β (TableRelabel.state e ∘ y)
  plane : StatisticImage θ β
    (subsequentialLimits (jointToSufficient ∘ TableRelabel.state e ∘ y))
  variation : ObservableVariation U β y
  affine : ∀ i, Tendsto (θ.discrepancy i ∘ TableRelabel.state e ∘ y) atTop (𝓝 0)
  interior : ∃ L : Set (ℝ × ℝ), IsCompact L ∧ L ⊆ Square ∧
    ∀ᶠ n in atTop, θ.project (TableRelabel.state e (y n)) ∈ L

theorem grid_selection (h : SourceData θ β V) (rel : TableRelabel U θ.tree e)
    {K : Set (Valuation S × Valuation S)} (hk : IsCompact K) (hy : ∀ n, y n ∈ K)
    (hc : IsJointChainSet U β (subsequentialLimits y)) (hv : ObservableVariation U β y) :
    GridSelection θ U e β y := by
  let f := TableRelabel.state e
  have hf : Continuous f := TableRelabel.state_continuous e
  have he : subsequentialLimits (f ∘ y) = f '' subsequentialLimits y :=
    continuous_grid_limits hk hy hf
  have hor := HasCompactJointOrbits.of_invariant hc.compact hc.domain hc.invariant
  obtain ⟨ha,hi⟩ := observed_plane rel hk hy hor
  obtain ⟨hj,hs⟩ := h.chain_images (rel.chains hc)
    (grid_nonsingleton hk hy hc.nonempty hv e _)
  have hk' := hk.image hf
  have hy' (n : ℕ) : (f ∘ y) n ∈ f '' K := mem_image_of_mem f (hy n)
  refine ⟨grid_of_joint hk hy ?_,grid_of_joint hk' hy' ?_,?_,hv,ha,hi⟩
  · obtain ⟨γ,T,hT,hd,hper,⟨t,s,hn⟩,hr⟩ := hj
    let g := TableRelabel.state e.symm
    refine ⟨g ∘ γ,T,hT,rel.symm.complete_trajectory hd,hper.comp g,
      ⟨t,s,fun eq => hn (TableRelabel.state_injective e.symm eq)⟩,?_⟩
    rw [range_comp,← hr,image_image]
    simp only [g,TableRelabel.state_left,image_id']
  · change JointImage θ β (subsequentialLimits (f ∘ y))
    rwa [he]
  · change StatisticImage θ β (subsequentialLimits (jointToSufficient ∘ (f ∘ y)))
    rwa [continuous_grid_limits hk' hy' contDiff_jointToSufficient.continuous,he]

end CQL.Cycling.Robust
