module

public import CQL.Hopf.Shadow
import Mathlib.Tactic.FinCases

/-!
# Compact attracting neighborhoods

Three coordinate systems will use the same estimate, applied to the
identity, the planar projection and the map to valuations and frequencies.
The neighborhood is relative to the indicated physical state space.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric
open scoped Topology

/-- Uniform forward attraction of an orbit K. The relative neighborhood
is compact and positively invariant. Solutions exist from every point of
this neighborhood. All solutions must approach K.
-/
def Attracts {E : Type*} [MetricSpace E] (D K : Set E) (sol : (ℝ → E) → Prop) : Prop :=
  ∃ U V : Set E, IsOpen U ∧ K ⊆ U ∧ K ⊆ D ∧ U ∩ D ⊆ V ∧ IsCompact V ∧ V ⊆ D ∧
    (∀ x ∈ V, ∃ z, z 0 = x ∧ sol z) ∧
    (∀ z, sol z → z 0 ∈ V → MapsTo z (Ici 0) V) ∧
    ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ z, sol z → z 0 ∈ V → infDist (z t) K < ε

theorem Attracts.convergence {E : Type*} [MetricSpace E] {D K : Set E} {sol : (ℝ → E) → Prop}
    (h : Attracts D K sol) : ∃ U, IsOpen U ∧ K ⊆ U ∧
    ∀ z, sol z → z 0 ∈ U ∩ D → Tendsto (fun t => infDist (z t) K) atTop (𝓝 0) := by
  obtain ⟨U,_,ho,hk,_,hu,_,_,_,_,hh⟩ := h
  refine ⟨U,ho,hk,fun z hz h₀ => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [hh ε he] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg infDist_nonneg]
  exact ht _ hz (hu h₀)

def basin (s δ : ℝ) : Set State :=
  {u | project u ∈ interior (tube s) ∧ ‖errors u‖ < δ}

def block (s δ : ℝ) := state s '' cylinder δ

@[fun_prop] theorem project_cont : Continuous project := by unfold project; fun_prop

@[fun_prop] theorem errors_cont : Continuous errors := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [errors] <;> fun_prop

theorem basin_open (s δ : ℝ) : IsOpen (basin s δ) :=
  (isOpen_interior.preimage project_cont).inter (isOpen_lt errors_cont.norm continuous_const)

theorem block_compact (s δ : ℝ) : IsCompact (block s δ) :=
  (compact_cylinder δ).image (state_smooth s).continuous

variable {s δ : ℝ} {Y : ℝ → ℝ} {T : ℝ ≃o ℝ}

theorem mem_block {u : State} (hu : u ∈ sufficientStateDomain Classes)
    (hp : project u ∈ tube s) (he : ‖errors u‖ ≤ δ) : u ∈ block s δ := by
  obtain ⟨n,hn,r,hr,heq⟩ := hp
  refine ⟨((n,r),errors u),⟨⟨hn,hr⟩,mem_closedBall_zero_iff.mpr he⟩,?_⟩
  change chartState (point s n r,errors u) = u
  rw [← heq]
  exact chartState_chartCoordinates hu.1.2

theorem basin_subset : basin s δ ∩ sufficientStateDomain Classes ⊆ block s δ :=
  fun _ hu => mem_block hu.2 (interior_subset hu.1.1) hu.1.2.le

theorem block_project : MapsTo project (block s δ) (tube s) := by
  rintro _ ⟨z,hz,rfl⟩
  have he : project (state s z) = point s z.1.1 z.1.2 :=
    congrArg Prod.fst (chartCoordinates_chartState (coords s z))
  exact ⟨_,hz.1.1,_,hz.1.2,he⟩

namespace Small

variable (h : Small s)
include h

theorem block_domain : block s δ ⊆ sufficientStateDomain Classes := by
  rintro _ ⟨z,hz,rfl⟩
  exact h.state_mem hz.1

theorem cycle_tube (hy : Branch s Y) : range (path s Y T) ⊆ interior (tube s) := by
  rintro _ ⟨t,rfl⟩
  exact h.tube_nhds (direction_unit _) (hy.mem _)

theorem cycle_basin (hδ : Trapping s δ) (hy : Branch s Y) :
    range (planePoint ∘ path s Y T) ⊆ basin s δ := by
  rintro _ ⟨t,rfl⟩
  simp only [Function.comp_apply,basin,mem_ofPred_eq,project_planePoint,(planePoint_mem_plane _).2,
    norm_zero]
  exact ⟨h.cycle_tube hy (mem_range_self t),hδ.1⟩

theorem block_invariant (hδ : Trapping s δ) {u : ℝ → State}
    (hu : IsSufficientTrajectoryOn baseTree (beta s) u (Ici 0))
    (h0 : u 0 ∈ block s δ) : MapsTo u (Ici 0) (block s δ) := by
  obtain ⟨w,hw,he⟩ := h0
  obtain ⟨z,hz,heq⟩ := h.lift_existing hδ hw he.symm hu
  exact fun t ht => ⟨_,hz.mem ht,(heq ht).symm⟩

theorem observe {E : Type*} [MetricSpace E] (hδ : Trapping s δ)
    (hy : Branch s Y) (T : ℝ ≃o ℝ) {F : State → E} (hc : ContinuousOn F (block s δ))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in atTop, ∀ u,
      IsSufficientTrajectoryOn baseTree (beta s) u (Ici 0) → u 0 ∈ block s δ →
      infDist (F (u t)) (range (F ∘ planePoint ∘ path s Y T)) < ε := by
  have H := (compact_cylinder δ).uniformContinuousOn_of_continuous
    (hc.comp (state_smooth s).continuous.continuousOn (mapsTo_image _ _))
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp H ε he
  filter_upwards [eventually_ge_atTop (0:ℝ),discrepancy_small (s := s) δ hd,
    h.shadow hδ hy hd] with t ht hb hs u hu h0
  obtain ⟨w,hw,he⟩ := h0
  obtain ⟨z,hz,heq⟩ := h.lift_existing hδ hw he.symm hu
  obtain ⟨θ,hθ⟩ := h.phase hz
  let y : Lift := ((direction (θ t),Y (θ t)),0)
  have hy' : y ∈ cylinder δ := ⟨⟨direction_unit _,hy.band_mem _⟩,mem_closedBall_self hδ.1.le⟩
  have hm : F (state s y) ∈ range (F ∘ planePoint ∘ path s Y T) := by
    refine ⟨T (θ t),?_⟩
    simp only [Function.comp_apply,path,T.symm_apply_apply,state,coords,y,chartState_on_plane]
  have hdist : dist (z t) y < d := by
    simp only [y,Prod.dist_eq,hθ.match_dir _ ht,dist_self,dist_zero_right,max_lt_iff,
      Real.dist_eq]
    exact ⟨⟨hd,hs z hz θ hθ⟩,hb z hz⟩
  rw [heq ht]
  exact (infDist_le_dist_of_mem hm).trans_lt (hclose _ (hz.mem ht) _ hy' hdist)

end Small
end CQL.Cycling.Hopf
