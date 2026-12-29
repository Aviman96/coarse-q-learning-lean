module

public import CQL.JointCycle.Classification

/-!
# The two charts give exactly corresponding limit sets

Eventual compactness permits the inverse inclusion after passing to
a subsequence. The map used in this direction multiplies valuations
and frequencies. No assertion of continuity at a zero denominator
is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem continuous_realTimeLimits {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Set X} {g : ℝ → X} {y : ℝ → Y} {f : X → Y}
    (hk : IsCompact A) (he : ∀ᶠ t in atTop, g t ∈ A)
    (hf : Continuous f) (hy : ∀ᶠ t in atTop, f (g t) = y t) :
    realTimeLimits y = f '' realTimeLimits g := by
  ext q
  constructor
  · rintro ⟨t,ht,hl⟩
    obtain ⟨x,_,j,hj,hx⟩ := hk.tendsto_subseq' (ht.eventually he).frequently
    have hu := ht.comp hj.tendsto_atTop
    refine ⟨x,⟨t ∘ j,hu,hx⟩,?_⟩
    exact tendsto_nhds_unique (((hf.tendsto x).comp hx).congr' (hu.eventually hy))
      (hl.comp hj.tendsto_atTop)
  · rintro ⟨x,⟨t,ht,hl⟩,rfl⟩
    exact ⟨t,ht,((hf.tendsto x).comp hl).congr' (ht.eventually hy)⟩

theorem statistic_limits (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0)) :
    realTimeLimits w =
      jointToSufficient '' realTimeLimits (sufficientToJoint ∘ w) := by
  obtain ⟨A,hA,_,hm⟩ := hw.toJoint.compact_containment
  refine continuous_realTimeLimits hA
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hm ht)
    contDiff_jointToSufficient.continuous ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact jointToSufficient_sufficientToJoint (mem_positiveFrequencyDomain.mpr (hw.1 ht).1.1)

theorem projected_limits (hw : IsJointTrajectoryOn θ.tree β w (Ici 0)) :
    realTimeLimits (θ.project ∘ w) = θ.project '' realTimeLimits w := by
  obtain ⟨A,hA,_,hm⟩ := hw.compact_containment
  exact continuous_realTimeLimits hA
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hm ht) θ.continuous_project
    (Eventually.of_forall fun _ => rfl)

end CQL.Cycling.Robust
