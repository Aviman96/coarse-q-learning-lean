module

public import CQL.CycleCapture.Trapping
public import CQL.Dynamics.JointChainSets
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Field.Periodic

/-!
# The cluster set of a trapped path is the whole cycle

Uniform attraction and equality invariance force membership.
A single point of the orbit suffices for the reverse inclusion
because the physical period is positive.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}
variable {K V : Set (Valuation S × Valuation S)} {p : Valuation S × Valuation S}

theorem Basin.subset (h : Basin T β K V) {L : Set (Valuation S × Valuation S)} (hl : L ⊆ V)
    (hi : ∀ t ≥ (0:ℝ), jointFlow T β t '' L = L) : L ⊆ K := by
  intro z hz
  have hc := (h.target.image contDiff_jointToSufficient.continuous).isClosed
  have hm : jointToSufficient z ∈ jointToSufficient '' K := by
    rw [← hc.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb,hw⟩ := h.long hε
    obtain ⟨y,hy,he⟩ := (show z ∈ jointFlow T β b '' L by rwa [hi b hb.le])
    obtain ⟨q,hq,hd⟩ := hw b le_rfl _ (hl hy)
    exact ⟨_,mem_image_of_mem _ hq,he ▸ hd⟩
  obtain ⟨q,hq,he⟩ := hm
  have inv {x : (Valuation S × Valuation S)} (hx : x ∈ V) : sufficientToJoint (jointToSufficient x) = x :=
    sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr (h.domain hx).2.1)
  have heq : q = z := (inv (h.inside hq)).symm.trans
    ((congrArg sufficientToJoint he).trans (inv (hl hz)))
  rwa [← heq]

theorem along {γ : ℝ → (Valuation S × Valuation S)} (hγ : IsJointTrajectoryOn T β γ univ)
    (s t : ℝ) (ht : 0 ≤ t) : jointFlow T β t (γ s) = γ (t+s) := by
  have hs : IsJointTrajectoryOn T β (fun u => γ (u+s)) (Ici 0) := by
    refine ⟨fun _ _ => hγ.1 (mem_univ _),?_⟩
    intro u _
    exact ((hasDerivWithinAt_univ.mp (hγ.2 (u+s) (mem_univ _))).comp_add_const u s).hasDerivWithinAt
  exact (jointFlow_unique T β (hγ.1 (mem_univ s)) (by simp) hs ht).symm

theorem whole {γ : ℝ → (Valuation S × Valuation S)} {P : ℝ} (hγ : IsJointTrajectoryOn T β γ univ)
    (hp : 0 < P) (hper : Function.Periodic γ P) {L : Set (Valuation S × Valuation S)}
    (hne : L.Nonempty) (hi : ∀ t ≥ (0:ℝ), jointFlow T β t '' L = L)
    (hl : L ⊆ range γ) : L = range γ := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨s,rfl⟩ := hl hz
  apply Subset.antisymm hl
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,he⟩ := hper.exists_mem_Ico hp t s
  have hm : jointFlow T β (u-s) (γ s) ∈ L := by
    rw [← hi _ (sub_nonneg.mpr hu.1)]
    exact mem_image_of_mem _ hz
  rwa [along hγ _ _ (sub_nonneg.mpr hu.1),sub_add_cancel,← he] at hm

end CQL.Capture
