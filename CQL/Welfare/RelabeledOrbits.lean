module

public import CQL.Examples.RobustPlane
public import CQL.Dynamics.TreeRelabel
public import CQL.Welfare.StrictLimits
public import CQL.Welfare.Accumulation
import Mathlib.Tactic.FunProp

/-!
# Relabeling joint limit sets and their welfare statistics

For the December 24 comparison at lines 6271–6353, the physical model can
have an arbitrary number of objective alternatives and inactive labels.
The three labels in its reduced table need not be named A, B and C.
All identities below hold for arbitrary finite active tables.
-/

@[expose] public section

noncomputable section

open Set Filter

namespace CQL.TableRelabel

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {U : ReducedTree S} {T : ReducedTree I} {e : S ≃ I} {β : Sensitivity}
  {K : Set (Valuation S × Valuation S)} {γ : ℝ → Valuation S × Valuation S}

omit [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I] in
theorem state_continuous (e : S ≃ I) : Continuous (state e) := by
  unfold state
  exact (continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_fst).prodMk
    (continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_snd)

omit [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I] in
theorem state_injective (e : S ≃ I) : Function.Injective (state e) := by
  intro x y he
  apply Prod.ext
  · funext i
    simpa [state] using congrFun (congrArg Prod.fst he) (e i)
  · funext i
    simpa [state] using congrFun (congrArg Prod.snd he) (e i)

omit [DecidableEq S] [DecidableEq I] in
theorem statistic_eq (e : S ≃ I) (p : Valuation S × Valuation S) :
    welfareStatistic (state e p) = welfareStatistic p :=
  e.symm.sum_comp (fun i => p.2 i * p.1 i)

theorem logit_welfare_eq (h : TableRelabel U T e) (β : Sensitivity) (V : Valuation S) :
    welfare U (logitProfile U.support β V) =
      welfare T (logitProfile T.support β (V ∘ e.symm)) := by
  rw [welfare_eq_sum_profileRewardMass, welfare_eq_sum_profileRewardMass]
  exact Fintype.sum_equiv e _ _ fun i => (h.rewardMass_eq β V i).symm

private theorem coarse_le {b : ℝ} (h : ∀ V, welfare U (logitProfile U.support 1 V) ≤ b) :
    coarseWelfare U ≤ b := by
  obtain ⟨q,hq,hmax⟩ := (isGreatest_coarseWelfare U).1
  rw [← hmax]
  have sub : range (logitProfile U.support 1) ⊆ {q | welfare U q ≤ b} := by
    rintro _ ⟨V,rfl⟩
    exact h V
  exact closure_minimal sub (isClosed_le (continuous_welfare U) continuous_const) hq

theorem coarse_eq (h : TableRelabel U T e) : coarseWelfare U = coarseWelfare T := by
  apply le_antisymm
  · refine coarse_le (fun V => ?_)
    rw [h.logit_welfare_eq]
    exact (isGreatest_coarseWelfare T).2 (mem_image_of_mem _
      (logitProfile_mem_commonScoreClosure _ _ _))
  · refine coarse_le (fun V => ?_)
    have he := h.logit_welfare_eq 1 (V ∘ e)
    rw [show (V ∘ e) ∘ e.symm = V by funext i; simp] at he
    rw [← he]
    exact (isGreatest_coarseWelfare U).2 (mem_image_of_mem _
      (logitProfile_mem_commonScoreClosure _ _ _))

theorem complete_trajectory (h : TableRelabel U T e) (hγ : IsJointTrajectoryOn U β γ univ) :
    IsJointTrajectoryOn T β (state e ∘ γ) univ := by
  refine ⟨fun _ ht => ?_,fun t ht => ?_⟩
  · have hs := hγ.1 ht
    exact ⟨trivial,fun i => hs.2.1 (e.symm i), (e.symm.sum_comp _).trans hs.2.2⟩
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    intro i
    obtain ⟨s,rfl⟩ := e.surjective i
    have H := (jointTrajectory_deriv_coords hγ.2 ht s).1
    simpa only [Function.comp_apply, state, jointDrift, normalizedDrift, Pi.sub_apply,
      h.propensity_eq, h.assessment_eq, e.symm_apply_apply] using H
  · apply hasDerivWithinAt_pi.mpr
    intro i
    obtain ⟨s,rfl⟩ := e.surjective i
    have H := (jointTrajectory_deriv_coords hγ.2 ht s).2
    simpa only [Function.comp_apply, state, jointDrift, Pi.sub_apply, h.propensity_eq,
      e.symm_apply_apply] using H

theorem compact_orbits (h : TableRelabel U T e) (hk : HasCompactJointOrbits U β K) :
    HasCompactJointOrbits T β (state e '' K) := by
  refine ⟨hk.compact.image (state_continuous e), ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨z,rfl,hz,hγ⟩ := hk.through p hp
  exact ⟨_,rfl,fun t => mem_image_of_mem _ (hz t), h.complete_trajectory hγ⟩

omit [DecidableEq S] [DecidableEq I] in
theorem welfare_image (e : S ≃ I) (K : Set (Valuation S × Valuation S)) :
    welfareStatistic '' (state e '' K) = welfareStatistic '' K := by
  rw [image_image]
  exact congrArg (· '' K) (funext (statistic_eq e))

theorem unique_sve_iff (h : TableRelabel U T e) (β : Sensitivity) :
    (∃! v, IsSVE U β v) ↔ ∃! v, IsSVE T β v := by
  constructor
  · rintro ⟨v,hv,hu⟩
    refine ⟨_,(h.sve_iff β v).mp hv,fun w hw => ?_⟩
    have he : (w ∘ e) ∘ e.symm = w := by funext i; simp
    rw [← hu (w ∘ e) ((h.sve_iff _ _).mpr (he.symm ▸ hw))]
    exact he.symm
  · rintro ⟨v,hv,hu⟩
    have he : (v ∘ e) ∘ e.symm = v := by funext i; simp
    refine ⟨v ∘ e,(h.sve_iff β _).mpr (he.symm ▸ hv),fun w hw => ?_⟩
    have hw' := hu _ ((h.sve_iff β _).mp hw)
    funext i
    simpa using congrFun hw' (e i)

end CQL.TableRelabel
