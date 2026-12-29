module

public import CQL.CycleCapture.Invariant
public import CQL.Hopf.Result
import Mathlib.Topology.MetricSpace.Thickening

/-! # The specified physical Hopf orbit has a compact basin for stopped tracking -/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric Cycling Cycling.Hopf
open scoped Topology
variable {β : Sensitivity} {q : ℝ → Pair} {τ : ℝ}

theorem orbit_statistic (h : AttractingCycle β q τ) :
    jointToSufficient ∘ sufficientToJoint ∘ planePoint ∘ q = planePoint ∘ q := by
  funext t
  exact jointToSufficient_sufficientToJoint (mem_positiveFrequencyDomain.mpr (h.statistic_curve.1 (mem_univ t)).1.1)

theorem hopf_basin (h : AttractingCycle β q τ) :
    ∃ V, Basin baseTree β (range (sufficientToJoint ∘ planePoint ∘ q)) V := by
  obtain ⟨U,W,hU,hKU,hKD,hUW,hW,hWD,_,_,ha⟩ := h.statistic
  have hc : IsCompact (range (planePoint ∘ q)) := by
    rw [← h.statistic_period.image_Icc h.cycle.positive 0]
    exact isCompact_Icc.image (continuousOn_univ.mp
      (HasDerivWithinAt.continuousOn h.statistic_curve.2))
  have hs : ∀ z ∈ sufficientToJoint '' W, jointToSufficient z ∈ W := by
    rintro _ ⟨w,hw,rfl⟩
    rwa [jointToSufficient_sufficientToJoint (w := w) (mem_positiveFrequencyDomain.mpr (hWD hw).1.1)]
  have hd : sufficientToJoint '' W ⊆ jointStateDomain Classes := by
    rintro _ ⟨w,hw,rfl⟩
    exact (sufficientToJoint_mem_iff w).2 (hWD hw)
  refine ⟨sufficientToJoint '' W,?_,?_,hd,?_,?_,?_,?_⟩
  · rw [← h.joint_period.image_Icc h.cycle.positive 0]
    exact isCompact_Icc.image (continuousOn_univ.mp
      (HasDerivWithinAt.continuousOn h.joint_curve.2))
  · exact hW.image_of_continuousOn fun w hw =>
      (differentiableAt_sufficientToJoint (w := w) (mem_positiveFrequencyDomain.mpr (hWD hw).1.1)).continuousAt.continuousWithinAt
  · rintro _ ⟨s,rfl⟩
    have hm := show (planePoint ∘ q) s ∈ range (planePoint ∘ q) from ⟨s,rfl⟩
    exact mem_image_of_mem _ (hUW ⟨hKU hm,hKD hm⟩)
  · rintro t ht _ ⟨s,rfl⟩
    exact ⟨t+s,(along h.joint_curve s t ht).symm⟩
  · obtain ⟨r,hr,hu⟩ := hc.exists_thickening_subset_open hU hKU
    refine ⟨r,hr,?_⟩
    rintro z hz _ ⟨s,rfl⟩ he
    have heq := congrFun (orbit_statistic h) s
    refine ⟨jointToSufficient z,hUW ⟨hu (mem_thickening_iff.mpr
      ⟨_,show (planePoint ∘ q) s ∈ range (planePoint ∘ q) from ⟨s,rfl⟩,?_⟩),(jointToSufficient_mem_iff _).2 hz⟩,
      sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hz.2.1)⟩
    rwa [← heq]
  · intro ε hε
    filter_upwards [ha ε hε] with t ht
    intro z hz
    have hc' := ht _ (jointFlow_trajectory baseTree β (hd hz)).toSufficient (by
      simpa only [Function.comp_apply,jointFlow_zero baseTree β (hd hz)] using hs z hz)
    obtain ⟨_,⟨s,rfl⟩,hs'⟩ := (infDist_lt_iff (range_nonempty _)).mp hc'
    refine ⟨(sufficientToJoint ∘ planePoint ∘ q) s,⟨s,rfl⟩,?_⟩
    change dist _ ((jointToSufficient ∘ sufficientToJoint ∘ planePoint ∘ q) s) < ε
    rwa [orbit_statistic h]

end CQL.Capture
