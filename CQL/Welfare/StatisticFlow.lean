module

public import CQL.Welfare.Statistic
public import CQL.Dynamics.JointFlowLaws
public import CQL.Dynamics.SufficientCoordinates
public import CQL.Equilibrium.Elementary
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Expected welfare and the joint harmonic dynamics

24 December 2026, Proposition 5, lines 1131–1147 and 1169–1174, and Appendix F.2,
lines 6170–6176 and 6216–6235 (physical PDF pp. 29 and 107–108).
The calculation is in joint coordinates (v,x), on the original learning clock.
Equality invariance supplies an interior time at either extremum of H.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The expected logit payoff is the propensity-weighted sum of class assessments. -/
theorem expectedWelfare_eq_sum_propensity_mul_assessment (T : ReducedTree S)
    (β : Sensitivity) (z : Valuation S × Valuation S) :
    expectedWelfare T β z = ∑ s, propensity T β z.1 s * assessment T β z.1 s := by
  rw [expectedWelfare, welfare_eq_sum_profileRewardMass]
  exact Finset.sum_congr rfl fun s _ =>
    (assessment_mul_propensity T β z.1 s).symm.trans (mul_comm _ _)

theorem continuous_expectedWelfare (T : ReducedTree S) (β : Sensitivity) :
    Continuous (expectedWelfare T β) :=
  (continuous_welfare T).comp
    ((continuous_logitProfile_joint T.support).comp (continuous_fst.prodMk continuous_const))

variable {T : ReducedTree S} {β : Sensitivity} {z : ℝ → Valuation S × Valuation S}
  {I : Set ℝ} {t : ℝ}

/-- The second sufficient coordinate is the historical frequency times the valuation.
Its forcing is the current per-class reward mass, including at zero sensitivity. -/
theorem IsJointTrajectoryOn.hasDerivWithinAt_frequency_mul_value
    (hz : IsJointTrajectoryOn T β z I) (ht : t ∈ I) (s : S) :
    HasDerivWithinAt (fun u => (z u).2 s * (z u).1 s)
      (propensity T β (z t).1 s * assessment T β (z t).1 s - (z t).2 s * (z t).1 s) I t := by
  have hd := hz.toSufficient.2 t ht
  change HasDerivWithinAt _ (sufficientDrift T β ((z t).2, (z t).2 * (z t).1)) I t at hd
  rw [sufficientDrift_at_weightedValuation T β _ (mem_positiveFrequencyDomain.mpr (hz.1 ht).2.1)]
    at hd
  rw [mul_comm (propensity _ _ _ _), assessment_mul_propensity]
  exact hasDerivWithinAt_pi.mp (hasFDerivAt_snd.comp_hasDerivWithinAt t hd) s

/-- F.2, lines 6220–6225. The within derivative also applies at endpoints. -/
theorem IsJointTrajectoryOn.hasDerivWithinAt_welfareStatistic
    (hz : IsJointTrajectoryOn T β z I) (ht : t ∈ I) :
    HasDerivWithinAt (welfareStatistic ∘ z)
      (expectedWelfare T β (z t) - welfareStatistic (z t)) I t := by
  rw [expectedWelfare_eq_sum_propensity_mul_assessment, welfareStatistic, ← Finset.sum_sub_distrib]
  exact HasDerivWithinAt.fun_sum fun s _ => hz.hasDerivWithinAt_frequency_mul_value ht s

/-- On a complete trajectory the ordinary derivative exists at every phase. -/
theorem IsJointTrajectoryOn.hasDerivAt_welfareStatistic
    (hz : IsJointTrajectoryOn T β z univ) (t : ℝ) :
    HasDerivAt (welfareStatistic ∘ z) (expectedWelfare T β (z t) - welfareStatistic (z t)) t :=
  (hz.hasDerivWithinAt_welfareStatistic (mem_univ t)).hasDerivAt Filter.univ_mem

theorem IsJointTrajectoryOn.continuousOn_expectedWelfare (hz : IsJointTrajectoryOn T β z I) :
    ContinuousOn (expectedWelfare T β ∘ z) I :=
  (continuous_expectedWelfare T β).comp_continuousOn (HasDerivWithinAt.continuousOn hz.2)

variable {L : Set (Valuation S × Valuation S)} {p : Valuation S × Valuation S}
  {a b : ℝ}

/-- Equality invariance provides a time-one preimage in the set. The derivative
along its orbit is two-sided at time one, even though the flow starts at zero. -/
theorem expectedWelfare_eq_welfareStatistic_of_isExtrOn
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hp : p ∈ L) (he : IsExtrOn welfareStatistic L p) :
    expectedWelfare T β p = welfareStatistic p := by
  obtain ⟨q, hq, hqp⟩ : p ∈ jointFlow T β 1 '' L := (hInv 1 zero_le_one).symm ▸ hp
  have hm : MapsTo (fun u => jointFlow T β u q) (Ici 0) L := by
    intro u hu
    exact (hInv u hu) ▸ mem_image_of_mem (jointFlow T β u) hq
  have hn : Ici (0 : ℝ) ∈ 𝓝 1 := Ici_mem_nhds zero_lt_one
  have hm' := (he.comp_of_mapsTo hm hqp).isLocalExtr hn
  have hd := (jointFlow_trajectory T β (hD hq)).hasDerivWithinAt_welfareStatistic
    (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
  have heq := sub_eq_zero.mp (hm'.hasDerivAt_eq_zero (hd.hasDerivAt hn))
  rwa [hqp] at heq

/-- Each attained lower endpoint of H on L is an expected welfare at that same point. -/
theorem welfareStatistic_min_mem_expectedWelfare
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hmin : IsLeast (welfareStatistic '' L) a) :
    a ∈ expectedWelfare T β '' L := by
  obtain ⟨p, hp, rfl⟩ := hmin.1
  have he : IsMinOn welfareStatistic L p := fun _ h => hmin.2 (mem_image_of_mem _ h)
  exact ⟨p, hp, expectedWelfare_eq_welfareStatistic_of_isExtrOn hD hInv hp he.isExtrOn⟩

/-- Each attained upper endpoint of H on L is an expected welfare at that same point. -/
theorem welfareStatistic_max_mem_expectedWelfare
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hmax : IsGreatest (welfareStatistic '' L) b) :
    b ∈ expectedWelfare T β '' L := by
  obtain ⟨p, hp, rfl⟩ := hmax.1
  have he : IsMaxOn welfareStatistic L p := fun _ h => hmax.2 (mem_image_of_mem _ h)
  exact ⟨p, hp, expectedWelfare_eq_welfareStatistic_of_isExtrOn hD hInv hp he.isExtrOn⟩

/-- F.2(i), lines 6232–6235. The constant itself agrees. Using attained extrema
allows the physical path to supply its actual liminf and limsup. -/
theorem welfareStatistic_const_iff
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hmin : IsLeast (welfareStatistic '' L) a) (hmax : IsGreatest (welfareStatistic '' L) b)
    (c : ℝ) :
    (∀ p ∈ L, welfareStatistic p = c) ↔ ∀ p ∈ L, expectedWelfare T β p = c := by
  constructor
  · intro hc p hp
    have he : IsMinOn welfareStatistic L p := fun q hq => (hc p hp).le.trans (hc q hq).ge
    exact (expectedWelfare_eq_welfareStatistic_of_isExtrOn hD hInv hp he.isExtrOn).trans (hc p hp)
  · intro hc p hp
    obtain ⟨q, hq, hqa⟩ := welfareStatistic_min_mem_expectedWelfare hD hInv hmin
    obtain ⟨r, hr, hrb⟩ := welfareStatistic_max_mem_expectedWelfare hD hInv hmax
    have hmem := mem_image_of_mem welfareStatistic hp
    exact le_antisymm ((hmax.2 hmem).trans (hrb.symm.trans (hc r hr)).le)
      (((hc q hq).symm.trans hqa).le.trans (hmin.2 hmem))

/-- The literal singleton formulation in F.2(i), with the same value c. -/
theorem welfareStatistic_image_eq_singleton_iff
    (hD : L ⊆ jointStateDomain S) (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L)
    (hmin : IsLeast (welfareStatistic '' L) a) (hmax : IsGreatest (welfareStatistic '' L) b)
    (c : ℝ) :
    welfareStatistic '' L = {c} ↔ ∀ p ∈ L, expectedWelfare T β p = c := by
  rw [← welfareStatistic_const_iff hD hInv hmin hmax]
  constructor
  · intro h p hp
    exact mem_singleton_iff.mp (h ▸ mem_image_of_mem welfareStatistic hp)
  · intro h
    obtain ⟨q, hq, _⟩ := hmin.1
    exact Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)
      (singleton_subset_iff.mpr ⟨q, hq, h q hq⟩)

end CQL
