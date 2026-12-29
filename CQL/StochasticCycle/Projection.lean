module

public import CQL.StochasticCycle.Relabel
public import CQL.Probability.CenteredNonconvergence

/-!
# Discrete accumulation and the inverse state dictionary

The index subsequences are strictly increasing. Compactness is used
for the reverse inclusion and to exclude a singleton by nonconvergence.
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

theorem continuous_grid_limits {E F : Type*} [MetricSpace E] [MetricSpace F]
    {u : ℕ → E} {f : E → F} {K : Set E} (hk : IsCompact K)
    (hu : ∀ n, u n ∈ K) (hf : Continuous f) :
    subsequentialLimits (f ∘ u) = f '' subsequentialLimits u := by
  apply Subset.antisymm
  · rintro w ⟨j,hj,hw⟩
    obtain ⟨p,_,l,hl,hp⟩ := hk.tendsto_subseq (x := u ∘ j) (fun n => hu (j n))
    exact ⟨p,⟨j ∘ l,hj.comp hl,hp⟩,
      tendsto_nhds_unique ((hf.tendsto p).comp hp) (hw.comp hl.tendsto_atTop)⟩
  · rintro _ ⟨p,⟨j,hj,hp⟩,rfl⟩
    exact ⟨j,hj,(hf.tendsto p).comp hp⟩

theorem grid_nonsingleton {K : Set (Valuation S × Valuation S)}
    (hk : IsCompact K) (hy : ∀ n, y n ∈ K) (hn : (subsequentialLimits y).Nonempty)
    (hv : ObservableVariation U β y) (e : S ≃ Classes) (p : Joint) :
    TableRelabel.state e '' subsequentialLimits y ≠ {p} := by
  rintro he
  obtain ⟨q,hq⟩ := hn
  apply hv.1
  refine ⟨q.1,Tendsto.fst_nhds (hk.tendsto_nhds_of_unique_mapClusterPt
    (y := q) (.of_forall hy) ?_)⟩
  intro z _ hz
  have one {w} (hw : w ∈ subsequentialLimits y) : TableRelabel.state e w = p :=
    mem_singleton_iff.mp (he ▸ mem_image_of_mem (TableRelabel.state e) hw)
  exact TableRelabel.state_injective e
    ((one (mem_subsequentialLimits_iff_mapClusterPt.mpr hz)).trans (one hq).symm)

/-- Both physical coordinate orders for the very same periodic solution. -/
def GridCycle (U : ReducedTree S) (β : Sensitivity) (y : ℕ → Valuation S × Valuation S) : Prop :=
  ∃ γ : ℝ → Valuation S × Valuation S, ∃ T > (0:ℝ),
    IsJointTrajectoryOn U β γ univ ∧ Function.Periodic γ T ∧ (∃ t s, γ t ≠ γ s) ∧
    subsequentialLimits y = range γ ∧
    IsSufficientTrajectoryOn U β (jointToSufficient ∘ γ) univ ∧
    Function.Periodic (jointToSufficient ∘ γ) T ∧
    (∃ t s, jointToSufficient (γ t) ≠ jointToSufficient (γ s)) ∧
    subsequentialLimits (jointToSufficient ∘ y) = range (jointToSufficient ∘ γ)

theorem grid_of_joint {K : Set (Valuation S × Valuation S)}
    (hk : IsCompact K) (hy : ∀ n, y n ∈ K)
    (h : ∃ γ : ℝ → Valuation S × Valuation S, ∃ T > (0:ℝ),
      IsJointTrajectoryOn U β γ univ ∧ Function.Periodic γ T ∧
      (∃ t s, γ t ≠ γ s) ∧ subsequentialLimits y = range γ) : GridCycle U β y := by
  obtain ⟨γ,T,hT,hd,hper,⟨t,s,hn⟩,he⟩ := h
  refine ⟨γ,T,hT,hd,hper,⟨t,s,hn⟩,he,hd.toSufficient,hper.comp _,⟨t,s,?_⟩,?_⟩
  · have inv (u : ℝ) : sufficientToJoint (jointToSufficient (γ u)) = γ u :=
      sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr (hd.1 (mem_univ u)).2.1)
    exact fun eq => hn ((inv t).symm.trans ((congrArg sufficientToJoint eq).trans (inv s)))
  · rw [continuous_grid_limits hk hy contDiff_jointToSufficient.continuous,he,range_comp]

end CQL.Cycling.Robust
