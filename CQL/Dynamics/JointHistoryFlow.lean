module

public import CQL.Dynamics.OneClassChainSet
public import CQL.Dynamics.CompleteJointTrajectory
import CQL.Dynamics.JointEulerTracking
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Backward histories on a compact joint chain set

December C.6, physical pp. 77–78. Negative dates are used only inside
an equality-invariant compact set of admissible pairs. Uniqueness to the
left makes the complete trajectory canonical on that set.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.IsJointChainSet
variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)} (hK : IsJointChainSet T β K)
  {p q : Valuation S × Valuation S}

include hK in
theorem injective_flow {t : ℝ} (ht : 0 ≤ t) : InjOn (jointFlow T β t) K := by
  obtain ⟨L,hL⟩ : ∃ L, LipschitzOnWith L (jointDrift T β) K := lipschitz_on_compact_in_open
    (isOpen_univ.prod (isOpen_positiveFrequencyDomain S)) (contDiffOn_jointDrift T β)
    hK.compact (fun z hz => ⟨mem_univ _,mem_positiveFrequencyDomain.mpr (hK.domain hz).2.1⟩)
  intro x hx y hy he
  have far (p : E) (hp : p ∈ K) := (jointFlow_trajectory T β (hK.domain hp)).2
  have eq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => jointDrift T β)
    (s := fun _ => K) (a := 0) (b := t) (fun _ _ => hL)
    ((far x hx).continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => ((far x hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt)
    (fun _ hs => hK.flow_mem hx hs.1.le)
    ((far y hy).continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => ((far y hy s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt)
    (fun _ hs => hK.flow_mem hy hs.1.le) he
  exact (jointFlow_zero T β (hK.domain hx)).symm.trans ((eq (left_mem_Icc.mpr ht)).trans
    (jointFlow_zero T β (hK.domain hy)))

/-- Values away from K are irrelevant. -/
def orbit (hK : IsJointChainSet T β K) (p : E) : ℝ → E := by
  classical
  exact if hp : p ∈ K then
    (exists_complete_joint_trajectory hK.domain hK.invariant hp).choose else fun _ => p

theorem orbit_spec (hp : p ∈ K) :
    hK.orbit p 0 = p ∧ (∀ t, hK.orbit p t ∈ K) ∧ IsJointTrajectoryOn T β (hK.orbit p) univ := by
  simpa only [orbit, dite_eq_left hp] using
    (exists_complete_joint_trajectory hK.domain hK.invariant hp).choose_spec

theorem orbit_deriv (hp : p ∈ K) (t : ℝ) :
    HasDerivAt (hK.orbit p) (jointDrift T β (hK.orbit p t)) t :=
  ((hK.orbit_spec hp).2.2.2 t (mem_univ t)).hasDerivAt (univ_mem)

theorem orbit_cont (hp : p ∈ K) : Continuous (hK.orbit p) :=
  continuous_iff_continuousAt.mpr fun t => (hK.orbit_deriv hp t).continuousAt

theorem orbit_forward (hp : p ∈ K) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hK.orbit p (t+u) = jointFlow T β t (hK.orbit p u) := by
  have tr : IsJointTrajectoryOn T β (fun s => hK.orbit p (s+u)) (Ici 0) := by
    refine ⟨fun s _ => hK.domain ((hK.orbit_spec hp).2.1 (s+u)), fun s _ => ?_⟩
    simpa only [Function.comp_def, one_smul] using
      ((hK.orbit_deriv hp (s+u)).scomp s ((hasDerivAt_id' s).add_const u)).hasDerivWithinAt
        (s := Ici 0)
  exact jointFlow_unique T β (hK.domain ((hK.orbit_spec hp).2.1 u)) (by simp) tr ht

theorem orbit_agrees (hp : p ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    hK.orbit p t = jointFlow T β t p := by
  simpa only [add_zero, (hK.orbit_spec hp).1] using hK.orbit_forward hp 0 ht

theorem orbit_shift (hp : p ∈ K) (u t : ℝ) :
    hK.orbit (hK.orbit p u) t = hK.orbit p (t+u) := by
  have hu := (hK.orbit_spec hp).2.1 u
  rcases le_total 0 t with ht | ht
  · rw [hK.orbit_agrees hu ht, hK.orbit_forward hp u ht]
  have hn := neg_nonneg.mpr ht
  apply hK.injective_flow hn ((hK.orbit_spec hu).2.1 t) ((hK.orbit_spec hp).2.1 (t+u))
  rw [← hK.orbit_forward hu t hn, ← hK.orbit_forward hp (t+u) hn,
    ← add_assoc, neg_add_cancel, zero_add, (hK.orbit_spec hu).1]

theorem orbit_continuousOn (t : ℝ) : ContinuousOn (fun p => hK.orbit p t) K := by
  have forward (u : ℝ) (hu : 0 ≤ u) : ContinuousOn (fun p => hK.orbit p u) K := by
    have hc : ContinuousOn (jointFlow T β u) K :=
      (jointFlow_continuousOn T β).comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hp => ⟨hu,hK.domain hp⟩)
    exact hc.congr fun _ hp => hK.orbit_agrees hp hu
  rcases le_total 0 t with ht | ht
  · exact forward t ht
  refine continuousOn_iff_isClosed.mpr fun A hA => ?_
  let G := fun p => hK.orbit p (-t)
  refine ⟨G '' (K ∩ A), ((hK.compact.inter_right hA).image_of_continuousOn
    ((forward (-t) (neg_nonneg.mpr ht)).mono inter_subset_left)).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨⟨hK.orbit p t, ⟨(hK.orbit_spec hq).2.1 t, hp⟩, ?_⟩, hq⟩
    simp only [G, hK.orbit_shift hq, neg_add_cancel, (hK.orbit_spec hq).1]
  · rintro ⟨⟨q,⟨hq,ha⟩,rfl⟩,hp⟩
    refine ⟨?_,hp⟩
    simpa only [mem_preimage, G, hK.orbit_shift hq, add_neg_cancel, (hK.orbit_spec hq).1] using ha

end CQL.IsJointChainSet
