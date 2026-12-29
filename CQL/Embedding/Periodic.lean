module

public import CQL.Embedding.Limits
public import CQL.Welfare.RobustOrbit

/-!
# Transfer of periodic omega-limit conclusions

December 24, lines 5523–5526 and 5551–5561. These are implications from
the corresponding three-class conclusions. They preserve the entire
limiting set, nonconstancy and any given positive period.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Embedding
open Cycling

variable {k : ℕ} (p : Table k) {β : Sensitivity} {I : Set ℝ}

theorem liftValues_injective : Function.Injective (liftValues p) :=
  Function.LeftInverse.injective (left_liftValues p)

theorem normalized_lift {v : ℝ → Valuation Classes}
    (hv : IsNormalizedTrajectoryOn (core p).tree β v I) :
    IsNormalizedTrajectoryOn (enlarged p) β (liftValues p ∘ v) I := by
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  rintro (s | j)
  · have he := congrFun (normalized_left p β (liftValues p (v t))) s
    exact (hasDerivWithinAt_pi.mp (hv t ht) s).congr_deriv he.symm
  · apply (hasDerivWithinAt_const t I (prize p j)).congr_deriv
    exact (sub_self (prize p j)).symm.trans (normalized_solo p β (liftValues p (v t)) j).symm

theorem joint_lift {γ : ℝ → Pair Classes} (hγ : IsJointTrajectoryOn (core p).tree β γ I) :
    IsJointTrajectoryOn (enlarged p) β (liftJoint p ∘ γ) I := by
  refine ⟨fun _ ht => lift_mem p (hγ.1 ht), ?_⟩
  intro t ht
  have hd := jointTrajectory_deriv_coords hγ.2 ht
  change HasDerivWithinAt (liftJoint p ∘ γ)
    (jointDrift (enlarged p) β (liftJoint p (γ t))) I t
  unfold jointDrift
  change HasDerivWithinAt _ (_, propensity (enlarged p) β (liftValues p (γ t).1) - _) _ _
  rw [← lift_propensity]
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    rintro (s | j)
    · apply (hd s).1.congr_deriv
      rw [propensity_left]
      change _ = mass p * _ / (mass p * _) *
        normalizedDrift (enlarged p) β (liftValues p (γ t).1) (.inl s)
      rw [mul_div_mul_left _ _ (mass_pos p).ne']
      exact congrArg (_ * ·) (congrFun (normalized_left p β (liftValues p (γ t).1)) s).symm
    · apply (hasDerivWithinAt_const t I (prize p j)).congr_deriv
      change 0 = _ * normalizedDrift (enlarged p) β (liftValues p (γ t).1) (.inr j)
      rw [normalized_solo]
      exact (mul_zero _).symm.trans (congrArg (_ * ·) (sub_self (prize p j)).symm)
  · apply hasDerivWithinAt_pi.mpr
    rintro (s | j)
    · exact ((hd s).2.const_mul (mass p)).congr_deriv (mul_sub _ _ _)
    · exact (hasDerivWithinAt_const t I (weight p j)).congr_deriv (sub_self _).symm

/-- A nonconstant orbit of the specified system with exactly the indicated range. -/
def PeriodicOrbit {E : Type*} (sol : (ℝ → E) → Set ℝ → Prop) (K : Set E) : Prop :=
  ∃ (γ : ℝ → E) (T : ℝ), 0 < T ∧ sol γ univ ∧ Function.Periodic γ T ∧
    (∃ t s, γ t ≠ γ s) ∧ range γ = K

theorem PeriodicOrbit.image {E F : Type*} {sol : (ℝ → E) → Set ℝ → Prop}
    {sol' : (ℝ → F) → Set ℝ → Prop} {K : Set E} {f : E → F}
    (h : PeriodicOrbit sol K) (hi : Function.Injective f)
    (hl : ∀ γ, sol γ univ → sol' (f ∘ γ) univ) : PeriodicOrbit sol' (f '' K) := by
  obtain ⟨γ,T,hT,hγ,hper,⟨t,s,hne⟩,rfl⟩ := h
  exact ⟨f ∘ γ,T,hT,hl γ hγ,fun u => congrArg f (hper u),
    ⟨t,s,hi.ne hne⟩, (range_comp f γ)⟩

theorem periodic_joint_image {K : Set (Pair Classes)}
    (h : Robust.PeriodicLimit (core p) β K) :
    PeriodicOrbit (IsJointTrajectoryOn (enlarged p) β) (liftJoint p '' K) :=
  PeriodicOrbit.image (sol := IsJointTrajectoryOn (core p).tree β) h
    (liftJoint_injective p) (fun _ => joint_lift p)

variable {p}

theorem normalized_stable_iff {v : ℝ → Valuation (Labels k)}
    (hv : IsNormalizedTrajectoryOn (enlarged p) β v (Ici 0)) (V : Valuation (Labels k))
    (hV : IsSVE (enlarged p) β V) :
    Tendsto v atTop (𝓝 V) ↔ Tendsto (left ∘ v) atTop (𝓝 (left V)) := by
  refine ⟨fun h => tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mp h (.inl s), fun h => ?_⟩
  exact ((sve_iff p β V).mp hV).2.symm ▸ normalized_lift_limit (normalized_extra_limit hv) h

theorem joint_stable_iff {z : ℝ → Pair (Labels k)}
    (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) (V : Valuation (Labels k))
    (hV : IsSVE (enlarged p) β V) :
    Tendsto z atTop (𝓝 (V, propensity (enlarged p) β V)) ↔
      Tendsto (coreTrajectory p z) atTop
        (𝓝 (left V, propensity (core p).tree β (left V))) := by
  have he : liftJoint p (left V, propensity (core p).tree β (left V)) =
      (V, propensity (enlarged p) β V) := by
    have e := ((sve_iff p β V).mp hV).2.symm
    exact Prod.ext e ((lift_propensity p (left V) β).trans
      (congrArg (propensity (enlarged p) β) e))
  rw [← he]
  refine ⟨fun h => ?_, core_lift_limit hz⟩
  have hc := (joint_extras hz).project h
  rw [recover_lift] at hc
  exact hc.comp (clock_tendsto (total_pos (hz.1 (mem_Ici.mpr le_rfl)).2) (mass_pos p))

/-- The normalized assertion off the global stable set transfers pointwise. -/
theorem normalized_periodic_transfer {V : Valuation (Labels k)} (hV : IsSVE (enlarged p) β V)
    (h : ∀ u, IsNormalizedTrajectoryOn (core p).tree β u (Ici 0) →
      ¬ Tendsto u atTop (𝓝 (left V)) →
      PeriodicOrbit (IsNormalizedTrajectoryOn (core p).tree β) (realTimeLimits u))
    {v : ℝ → Valuation (Labels k)} (hv : IsNormalizedTrajectoryOn (enlarged p) β v (Ici 0))
    (hn : ¬ Tendsto v atTop (𝓝 V)) :
    PeriodicOrbit (IsNormalizedTrajectoryOn (enlarged p) β) (realTimeLimits v) := by
  rw [normalized_limits hv]
  exact (h _ (normalized_projection hv) (mt (normalized_stable_iff hv V hV).mpr hn)).image
    (liftValues_injective p) (fun _ => normalized_lift p)

/-- The asynchronous assertion off the global stable set transfers on its own clock. -/
theorem joint_periodic_transfer {V : Valuation (Labels k)} (hV : IsSVE (enlarged p) β V)
    (h : ∀ u, IsJointTrajectoryOn (core p).tree β u (Ici 0) →
      ¬ Tendsto u atTop (𝓝 (left V, propensity (core p).tree β (left V))) →
      Robust.PeriodicLimit (core p) β (realTimeLimits u))
    {z : ℝ → Pair (Labels k)} (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0))
    (hn : ¬ Tendsto z atTop (𝓝 (V, propensity (enlarged p) β V))) :
    PeriodicOrbit (IsJointTrajectoryOn (enlarged p) β) (realTimeLimits z) := by
  rw [joint_limits hz]
  exact periodic_joint_image p (h _ (joint_projection hz) (mt (joint_stable_iff hz V hV).mpr hn))

end CQL.Embedding
