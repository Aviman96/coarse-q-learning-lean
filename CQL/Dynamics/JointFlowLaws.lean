module

public import CQL.Dynamics.ForwardExistence

/-! ## The actual joint forward flow

Appendix A, Proposition A.5, lines 319–330. The time-first ambient map below
represents the unique solution of the joint ODE at every admissible initial pair.
Its flow properties concern nonnegative times and strictly positive simplex frequencies.
-/

@[expose] public section
noncomputable section
open Set
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

theorem exists_unique_joint_path {q : Valuation S × Valuation S} (hq : q ∈ jointStateDomain S) :
    ∃ z : ℝ → Valuation S × Valuation S, z 0 = q ∧ IsJointTrajectoryOn T β z (Ici 0) ∧
      ∀ w, w 0 = q → IsJointTrajectoryOn T β w (Ici 0) → EqOn w z (Ici 0) :=
  exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩

/-- The joint forward flow in the manuscript's valuation/frequency order. -/
def jointFlow (t : ℝ) (q : Valuation S × Valuation S) : Valuation S × Valuation S :=
  by classical exact if hq : q ∈ jointStateDomain S then (exists_unique_joint_path T β hq).choose t else q

variable {q : Valuation S × Valuation S}

theorem jointFlow_zero (hq : q ∈ jointStateDomain S) : jointFlow T β 0 q = q := by
  simpa [jointFlow,hq] using (exists_unique_joint_path T β hq).choose_spec.1

theorem jointFlow_trajectory (hq : q ∈ jointStateDomain S) :
    IsJointTrajectoryOn T β (fun t => jointFlow T β t q) (Ici 0) := by
  simpa [jointFlow,hq] using (exists_unique_joint_path T β hq).choose_spec.2.1

theorem jointFlow_unique (hq : q ∈ jointStateDomain S) {z : ℝ → Valuation S × Valuation S}
    (hzero : z 0 = q) (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    EqOn z (fun t => jointFlow T β t q) (Ici 0) := by
  simpa [jointFlow,hq] using (exists_unique_joint_path T β hq).choose_spec.2.2 z hzero hz

theorem jointFlow_mem (hq : q ∈ jointStateDomain S) {t : ℝ} (ht : 0 ≤ t) :
    jointFlow T β t q ∈ jointStateDomain S := (jointFlow_trajectory T β hq).1 ht

theorem jointFlow_add (hq : q ∈ jointStateDomain S) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    jointFlow T β (t+u) q = jointFlow T β t (jointFlow T β u q) := by
  let z := fun s => jointFlow T β s q
  have h := jointFlow_trajectory T β hq
  have htrans : IsJointTrajectoryOn T β (fun s => z (s+u)) (Ici 0) := by
    refine ⟨fun s hs => h.1 (add_nonneg hs hu), fun s hs => ?_⟩
    have hd : HasDerivWithinAt (fun x : ℝ => x+u) 1 (Ici 0) s :=
      ((hasDerivAt_id' s).add_const u).hasDerivWithinAt
    simpa only [Function.comp_def, one_smul] using
      (h.2 (s+u) (add_nonneg hs hu)).scomp s hd (fun x hx => add_nonneg hx hu)
  exact jointFlow_unique T β (jointFlow_mem T β hq hu) (by simp [z]) htrans ht

end CQL
