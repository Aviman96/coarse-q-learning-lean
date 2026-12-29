module

public import CQL.Hopf.Attraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Attraction for (E.7), (E.3) and the original valuation-frequency system -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric
open scoped Topology

abbrev Planar (β : Sensitivity) (q : ℝ → Pair) :=
  IsIntegralCurveOn q (fun _ => planarDrift β) (Ici 0)

abbrev Sufficient (β : Sensitivity) (w : ℝ → State) :=
  IsSufficientTrajectoryOn baseTree β w (Ici 0)

abbrev Joint (β : Sensitivity) (w : ℝ → State) :=
  IsJointTrajectoryOn baseTree β w (Ici 0)

theorem positive_filter {x d : ℝ → ℝ} (hi : 0 < x 0)
    (hp : ∀ t, 0 < d t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt x (d t - x t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : 0 < x t := by
  let B (q : ℝ) := -(exp (-q)*x 0)
  have hb (q : ℝ) : HasDerivAt B (exp (-q)*x 0) q := by
    refine (((hasDerivAt_id' q).neg.exp.mul_const (x 0)).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hc : ContinuousOn x (Icc 0 t) :=
    fun q hq => ((hd q hq.1).mono Icc_subset_Ici_self).continuousWithinAt
  have he : -x t ≤ B t := by
    refine image_le_of_deriv_right_lt_deriv_boundary hc.neg
      (fun q hq => ((hd q hq.1).mono (Ici_subset_Ici.mpr hq.1)).neg)
      (by simp [B]) hb ?_ (right_mem_Icc.mpr ht)
    intro q _ heq
    change -x q = -(exp (-q)*x 0) at heq
    linarith [hp q]
  exact (mul_pos (exp_pos _) hi).trans_le (neg_le_neg_iff.mp he)

theorem filter_mem {x d : ℝ → ℝ} (hi : x 0 ∈ Ioo (0:ℝ) 1) (hp : ∀ t, d t ∈ Ioo (0:ℝ) 1)
    (hd : ∀ t ≥ 0, HasDerivWithinAt x (d t - x t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Ioo (0:ℝ) 1 := by
  refine ⟨positive_filter hi.1 (fun t => (hp t).1) hd ht, sub_pos.mp ?_⟩
  refine positive_filter (x := fun t => 1 - x t) (d := fun t => 1 - d t)
    (sub_pos.mpr hi.2) (fun t => sub_pos.mpr (hp t).2) ?_ ht
  exact fun q hq => ((hd q hq).const_sub 1).congr_deriv (by ring)

variable {s δ : ℝ} {Y : ℝ → ℝ} {T : ℝ ≃o ℝ}
variable {β : Sensitivity} {p : ℝ → Pair} {P : ℝ}

theorem planar_interior (hp : Planar β p) (h0 : p 0 ∈ square) : MapsTo p (Ici 0) square := by
  let d (q : ℝ) := shares β (recovered (3/2) (p q).1 (p q).2)
  have hm (q) : d q ∈ square := shares_mem _ _
  intro t ht
  refine ⟨filter_mem (x := fun q => (p q).1) h0.1 (fun q => (hm q).1) ?_ ht,
    filter_mem (x := fun q => (p q).2) h0.2 (fun q => (hm q).2) ?_ ht⟩
  · intro q hq
    have H := hasFDerivAt_fst.comp_hasDerivWithinAt _ (hp q hq)
    exact H
  · intro q hq
    have H := hasFDerivAt_snd.comp_hasDerivWithinAt _ (hp q hq)
    exact H

theorem tube_compact (s : ℝ) : IsCompact (tube s) := by
  have he : tube s = (fun x => QR (x,s)) '' annulus := by
    ext p
    constructor
    · rintro ⟨n,hn,r,hr,hp⟩
      exact ⟨(n,r),⟨hn,hr⟩,hp.symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,_,hx.2,rfl⟩
  rw [he]
  exact compact_annulus.image (QR_smooth.continuous.comp (continuous_id.prodMk continuous_const))

theorem Cycle.sufficient (hp : Cycle β p P) :
    IsSufficientTrajectoryOn baseTree β (planePoint ∘ p) univ :=
  plane_trajectory (fun t _ => hp.mem t) (fun t _ => (hp.deriv t).hasDerivWithinAt)

theorem joint_inverse {u : State} (hu : u ∈ sufficientStateDomain Classes) :
    jointToSufficient (sufficientToJoint u) = u :=
  jointToSufficient_sufficientToJoint (mem_positiveFrequencyDomain.mpr hu.1.1)

theorem sufficient_inverse {u : State} (hu : u ∈ jointStateDomain Classes) :
    sufficientToJoint (jointToSufficient u) = u :=
  sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hu.2.1)

namespace Small

variable (h : Small s)
include h

theorem plane_block (hδ : Trapping s δ) {p : Pair} (hp : p ∈ tube s) :
    planePoint p ∈ block s δ := by
  refine mem_block ((planePoint_admissible_iff _).mpr
    (square_subset_chartDomain (h.tube_square hp))) (by simpa using hp) ?_
  rw [(planePoint_mem_plane _).2,norm_zero]
  exact hδ.1.le

theorem attracts_planar (hδ : Trapping s δ) (hy : Branch s Y) (T : ℝ ≃o ℝ) :
    Attracts square (range (path s Y T)) (Planar (beta s)) := by
  refine ⟨interior (tube s),tube s,isOpen_interior,h.cycle_tube hy,
    (h.cycle_tube hy).trans (interior_subset.trans h.tube_square),fun _ hq => interior_subset hq.1,
    tube_compact _,h.tube_square,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,h0,hu,_⟩ := exists_unique_sufficient_forward baseTree (beta s) (planePoint p)
      (h.block_domain (h.plane_block hδ hp))
    exact ⟨project ∘ u,by simp [h0],
      project_trajectory hu (plane_invariant hu (by rw [h0]; exact planePoint_mem_plane _))⟩
  · intro p hp h0 t ht
    have hw := plane_trajectory (planar_interior hp (h.tube_square h0)) hp
    have hm := block_project (h.block_invariant hδ hw (h.plane_block hδ h0) ht)
    simpa using hm
  · intro ε he
    filter_upwards [h.observe hδ hy T project_cont.continuousOn he] with t ht p hp h0
    have hw := plane_trajectory (planar_interior hp (h.tube_square h0)) hp
    have hm := ht (planePoint ∘ p) hw (h.plane_block hδ h0)
    simpa [Function.comp_def] using hm

theorem attracts_sufficient (hδ : Trapping s δ) (hy : Branch s Y) (T : ℝ ≃o ℝ) :
    Attracts (sufficientStateDomain Classes) (range (planePoint ∘ path s Y T))
      (Sufficient (beta s)) := by
  refine ⟨basin s δ,block s δ,basin_open _ _,h.cycle_basin hδ hy,?_,basin_subset,
    block_compact _ _,h.block_domain,?_,fun _ hu h0 => h.block_invariant hδ hu h0,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (planePoint_admissible_iff _).mpr (square_subset_chartDomain (h.frame
      (direction_unit (T.symm t)) (hy.band_mem (T.symm t))).interior)
  · intro p hp
    obtain ⟨u,h0,hu,_⟩ := exists_unique_sufficient_forward baseTree (beta s) p (h.block_domain hp)
    exact ⟨u,h0,hu⟩
  · exact fun _ he => h.observe hδ hy T (F := id) continuousOn_id he

theorem joint_cont : ContinuousOn sufficientToJoint (block s δ) :=
  fun _ hu => (differentiableAt_sufficientToJoint
    (mem_positiveFrequencyDomain.mpr (h.block_domain hu).1.1)).continuousAt.continuousWithinAt

theorem attracts_joint (hδ : Trapping s δ) (hy : Branch s Y) (T : ℝ ≃o ℝ)
    (hp : Cycle (beta s) (path s Y T) (T turn)) :
    Attracts (jointStateDomain Classes) (range (sufficientToJoint ∘ planePoint ∘ path s Y T))
      (Joint (beta s)) := by
  refine ⟨jointToSufficient ⁻¹' basin s δ,sufficientToJoint '' block s δ,
    (basin_open _ _).preimage contDiff_jointToSufficient.continuous,?_,?_,?_,
    (block_compact _ _).image_of_continuousOn h.joint_cont,?_,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    change jointToSufficient (sufficientToJoint ((planePoint ∘ path s Y T) t)) ∈ basin s δ
    rw [joint_inverse (hp.sufficient.1 (mem_univ t))]
    exact h.cycle_basin hδ hy (mem_range_self t)
  · rintro _ ⟨t,rfl⟩
    exact hp.sufficient.toJoint.1 (mem_univ t)
  · intro w hw
    exact ⟨_,basin_subset ⟨hw.1,(jointToSufficient_mem_iff _).mpr hw.2⟩,sufficient_inverse hw.2⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (sufficientToJoint_mem_iff _).mpr (h.block_domain hx)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,h0,hu,_⟩ := exists_unique_sufficient_forward baseTree (beta s) x (h.block_domain hx)
    exact ⟨sufficientToJoint ∘ u,congrArg sufficientToJoint h0,hu.toJoint⟩
  · rintro w hw ⟨u,hu,hu'⟩ t ht
    have h₀ : (jointToSufficient ∘ w) 0 ∈ block s δ := by
      rw [Function.comp_apply,← hu',joint_inverse (h.block_domain hu)]
      exact hu
    exact ⟨_,h.block_invariant hδ hw.toSufficient h₀ ht,sufficient_inverse (hw.1 ht)⟩
  · intro ε he
    filter_upwards [eventually_ge_atTop (0:ℝ),h.observe hδ hy T h.joint_cont he]
      with t ht H w hw h₀
    obtain ⟨u,hu,hu'⟩ := h₀
    have hi : (jointToSufficient ∘ w) 0 ∈ block s δ := by
      rw [Function.comp_apply,← hu',joint_inverse (h.block_domain hu)]
      exact hu
    have hd := H _ hw.toSufficient hi
    rw [Function.comp_apply,sufficient_inverse (hw.1 ht)] at hd
    exact hd

end Small
end CQL.Cycling.Hopf
