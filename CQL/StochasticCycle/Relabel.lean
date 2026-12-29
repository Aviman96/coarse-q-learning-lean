module

public import CQL.JointCycle.Persistent
public import CQL.Welfare.RelabeledOrbits

/-!
# Relabeling the physical chain set

The discrete process is indexed by active objective labels. We transport
the restricted forward flow on its cluster set and retain the reverse
dictionary for entire solutions.
-/

@[expose] public section
noncomputable section
open Set
namespace CQL.TableRelabel
variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {U : ReducedTree S} {T : ReducedTree I} {e : S ≃ I} {β : Sensitivity}

theorem symm (h : TableRelabel U T e) : TableRelabel T U e.symm := by
  have inv (w : Finset I) : (w.image e.symm).image e = w := by
    simp [Finset.image_image]
  have mass (w : Finset I) : mass0 T w = mass0 U (w.image e.symm) := by
    rw [h.1,inv]
  refine ⟨mass,?_⟩
  intro w i hi
  have hw : w.val.image e.symm ∈ U.support.menus := by
    rw [← mass0_pos_iff,← mass,mass0_pos_iff]
    exact w.property
  simpa only [inv,e.apply_symm_apply] using
    (h.2 ⟨w.val.image e.symm,hw⟩ (e.symm i) (Finset.mem_image_of_mem _ hi)).symm

omit [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I] in
theorem state_left (e : S ≃ I) (q : Valuation S × Valuation S) :
    state e.symm (state e q) = q := by
  ext i <;> simp [state]

omit [DecidableEq S] [DecidableEq I] in
theorem state_domain (e : S ≃ I) {q : Valuation S × Valuation S}
    (hq : q ∈ jointStateDomain S) : state e q ∈ jointStateDomain I :=
  ⟨trivial,fun i => hq.2.1 (e.symm i),(e.symm.sum_comp q.2).trans hq.2.2⟩

theorem flow (h : TableRelabel U T e) (q : Valuation S × Valuation S)
    (hq : q ∈ jointStateDomain S) (t : ℝ) (ht : 0 ≤ t) :
    jointFlow T β t (state e q) = state e (jointFlow U β t q) := by
  have hor := h.trajectory (jointFlow_trajectory U β hq)
  exact (jointFlow_unique T β (state_domain e hq)
    (congrArg (state e) (jointFlow_zero U β hq)) hor ht).symm

theorem chains (h : TableRelabel U T e) {K : Set (Valuation S × Valuation S)}
    (hk : IsJointChainSet U β K) : IsJointChainSet T β (state e '' K) := by
  have he := fun q (hq : q ∈ K) => h.flow (β := β) q (hk.domain hq)
  refine ⟨hk.nonempty.image _,hk.compact.image (state_continuous e),
    image_subset_iff.mpr (fun _ hx => state_domain _ (hk.domain hx)),?_,
    Cycling.Robust.project_chains hk.compact (state_continuous e).continuousOn he hk.chain⟩
  intro t ht
  calc
    jointFlow T β t '' (state e '' K) = state e '' (jointFlow U β t '' K) := by
      rw [image_image,image_image]
      exact image_congr (fun q hq => he q hq t ht)
    _ = _ := by rw [hk.invariant t ht]

end CQL.TableRelabel
