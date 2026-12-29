module

public import CQL.Folds.JointTransfer
public import CQL.Folds.Manifold
public import CQL.Folds.CramerPair

/-!
# The two generic regimes for the equilibrium graph

The same set works at every sensitivity, including zero. The chart
condition gives an embedded real-analytic curve with boundary. The
first and second derivatives refer to the actual sensitivity, and
the pair assertion uses actual equilibrium fibers.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Set Filter MeasureTheory Regularity
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]

def PairAt (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  ∃ J : ℝ, J ≠ 0 ∧ ∀ W ∈ 𝓝 v, ∃ U ∈ 𝓝 v, U ⊆ W ∧ ∀ᶠ b : Sensitivity in 𝓝 β,
    (J * ((b:ℝ) - (β:ℝ)) < 0 → U ∩ sveSet T b = ∅) ∧
    (0 < J * ((b:ℝ) - (β:ℝ)) →
      ∃ u w, u ≠ w ∧ U ∩ sveSet T b = {u,w} ∧
        orientationDet T b u < 0 ∧ 0 < orientationDet T b w)

structure MorseGraph (T : ReducedTree S) : Prop where
  unique_boundary : ∃! v, IsSVE T 0 v
  chart : ∀ (β : Sensitivity) (v : Valuation S), IsSVE T β v →
    ∃ (u : Plane S → ℝ) (x : ℝ → Plane S),
      Coordinate T (v,(β:ℝ)) u x ∧
      (RegularAt T β v → HasDerivAt (fun t => (x t).2) 1 0) ∧
      (¬ RegularAt T β v → 0 < (β:ℝ) ∧ HasDerivAt (fun t => (x t).2) 0 0 ∧
        iteratedDeriv 2 (fun t => (x t).2) 0 ≠ 0)
  fold : ∀ (β : Sensitivity) (v : Valuation S), IsSVE T β v → ¬ RegularAt T β v →
    (∃ g x, IsCramerChart (equation T) (v,(β:ℝ)) g x) ∧ PairAt T β v

variable {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem pair_at {g : Plane S → Plane S} {x : ℝ → Plane S}
    (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) (hs : ¬ RegularAt T β v) :
    PairAt T β v := by
  have hn := not_ne_iff.mp (mt (state_regular T β v).mp hs)
  refine ⟨foldJacobian (equation T) (v,(β:ℝ)),?_,?_⟩
  · simpa only [c.at_zero] using c.jacobian_ne.self_of_nhds
  intro W hW
  obtain ⟨U,hU,huw,h⟩ := c.hasPair (analytic_equation T _) hn W hW
  refine ⟨U,hU,huw,?_⟩
  filter_upwards [(NNReal.continuous_coe.tendsto β).eventually h] with b hb
  constructor
  · intro hn'
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hw,hv⟩
    exact hb.1 hn' w hw ((equation_iff _ _ _).mpr hv)
  · intro hp
    obtain ⟨u,hu,w,hw,hne,hd,hd',hz⟩ := hb.2 hp
    rw [determinant_eq] at hd hd'
    refine ⟨u,w,hne,?_,hd,hd'⟩
    ext z
    constructor
    · rintro ⟨hu',he⟩
      exact (hz _ hu').mp ((equation_iff _ _ _).mpr he)
    · rintro (rfl | h')
      · exact ⟨hu,(equation_iff _ _ _).mp ((hz _ hu).mpr (Or.inl rfl))⟩
      · rw [mem_singleton_iff] at h'
        subst z
        exact ⟨hw,(equation_iff _ _ _).mp ((hz _ hw).mpr (Or.inr rfl))⟩

theorem Good.morse (h : Good (equation T)) : MorseGraph T := by
  refine ⟨existsUnique_isSVE_zero T,?_,?_⟩
  · intro b w hw
    by_cases hr : RegularAt T b w
    · obtain ⟨u,x,c,hd,_⟩ := regular_coordinate hw hr
      exact ⟨u,x,c,fun _ => hd,fun hn => (hn hr).elim⟩
    · obtain ⟨g,x,c⟩ := singular_chart h hw hr
      exact ⟨_,x,fold_coordinate hw hr c,fun hn => (hr hn).elim,
        fun _ => ⟨singular_pos hw hr,c.first,c.nondegenerate⟩⟩
  · intro b w hw hn
    obtain ⟨g,x,c⟩ := singular_chart h hw hn
    exact ⟨⟨g,x,c⟩,pair_at c hn⟩

theorem joint_folds (H : MenuSupport S) :
    Generically (fun p : Parameters H => MorseGraph ⟨H,p⟩) :=
  ⟨goodSet H,good_residual H,by
    obtain ⟨ω,hω⟩ := H.support_ne
    exact ⟨⟨ω,hω⟩,good_null H _⟩,fun _ hp => Good.morse hp⟩

theorem fixed_folds {H : MenuSupport S} (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, MorseGraph ⟨H,table m π⟩ :=
  ⟨fixed m,fixed_residual m,ae_iff.mp (fixed_ae m volume),fun _ hp => Good.morse hp⟩

end CQL.Folds
