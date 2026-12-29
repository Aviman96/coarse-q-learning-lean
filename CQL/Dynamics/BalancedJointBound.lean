module

public import CQL.Dynamics.BalancedDissipation
public import CQL.Dynamics.LocalContractionStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative joint convergence

December 24, Appendix I, physical pp. 148–149, lines 9459–9465. A
common starting valuation bound and a common positive initial frequency
floor yield a uniform estimate on the entire joint path.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Real Set

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
    {β : Sensitivity} {c : ℝ}

/-- Select a floor common to all classes and all valuations in a given
compact set. -/
theorem propensity_floor (T : ReducedTree S) (β : Sensitivity) {H : Set (Valuation S)}
    (hH : IsCompact H) : ∃ d > 0, ∀ v ∈ H, ∀ s, d ≤ propensity T β v s := by
  let := T.support.nonempty_class
  choose f hf hb using fun s => exists_pos_le_propensity_on_isCompact T β s hH
  exact ⟨Finset.univ.inf' Finset.univ_nonempty f,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hf i,
    fun v hv s => (Finset.inf'_le f (Finset.mem_univ s)).trans (hb s v hv)⟩

/-- A common enclosing box suffices for both a frequency floor and a
Lipschitz bound on the forcing of the historical frequency filter. -/
private theorem joint_bounds (h : Balanced T c) (β : Sensitivity) (R : ℝ)
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ d > 0, ∃ L ≥ (0 : ℝ), ∀ z : ℝ → Valuation S × Valuation S,
      IsJointTrajectoryOn T β z (Ici 0) → dist (z 0).1 (fun _ => c) ≤ R →
      (∀ s, d₀ ≤ (z 0).2 s) → ∀ u ≥ 0,
        (∀ s, d ≤ (z u).2 s) ∧ dist (propensity T β (z u).1) (propensity T β (fun _ => c)) ≤
          L * dist (z u).1 (fun _ => c) := by
  let l := fun s => min (payoffMin T s) (c - R)
  let r := fun s => max (payoffMax T s) (c + R)
  have hK : payoffBox T ⊆ Icc l r := fun v hv =>
    ⟨fun s => (min_le_left _ _).trans (hv.1 s), fun s => (hv.2 s).trans (le_max_left _ _)⟩
  have hp : (fun _ : S => c) ∈ Icc l r :=
    hK ((h.isSVE β).symm ▸ assessment_mem_payoffBox T β (fun _ => c))
  have hk : IsCompact (Icc l r) := isCompact_Icc
  obtain ⟨a,ha,hfloor⟩ := propensity_floor T β hk
  obtain ⟨L,hL⟩ := (contDiff_propensity T β).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc l r) hk
  refine ⟨min d₀ a, lt_min hd₀ ha, L, L.coe_nonneg, ?_⟩
  intro z hz hv hx u hu
  have hi (s : S) : |(z 0).1 s - c| ≤ R := (dist_le_pi_dist _ _ s).trans hv
  have hb : (z 0).1 ∈ Icc l r :=
    ⟨fun s => (min_le_right _ _).trans (by linarith [(abs_le.mp (hi s)).1]),
     fun s => (le_max_right _ _).trans' (by linarith [(abs_le.mp (hi s)).2])⟩
  have hbox := valuationTrappingBox_subset_Icc T hK hb
  have hw : IsJointTrajectoryOn T β z (Icc 0 u) :=
    ⟨fun _ ht => hz.1 ht.1,hz.2.mono Icc_subset_Ici_self⟩
  have hend : u ∈ Icc 0 u := ⟨hu,le_rfl⟩
  exact ⟨fun s => (min_le_min_right a (hx s)).trans (hw.frequency_lower_bounds hend s
    (fun v hv => hfloor v (hbox hv) s)).2,
    hL.dist_le_mul _ (hbox (hw.mapsTo_valuationTrappingBox hend)) _ hp⟩

/-- The frequency error from its equilibrium obeys a forced unit filter. -/
private theorem frequency_error {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) {p : Valuation S} {K : ℝ}
    (hK : 0 ≤ K) (hforcing : ∀ t ≥ 0,
      dist (propensity T β (z t).1) p ≤ K * exp (-(1/2*t))) {t : ℝ} (ht : 0 ≤ t) :
    dist (z t).2 p ≤ exp (-(1/2*t)) * (dist (z 0).2 p + 2*K) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply norm_filter_le_exp (x := fun u => (z u).2 - p)
    (f := fun u => propensity T β (z u).1 - p) le_rfl hK ht
  · intro u hu
    rw [sub_sub_sub_cancel_right]
    exact (hasFDerivAt_snd.comp_hasDerivWithinAt u (hz.2 u hu)).sub_const p
  · intro u hu
    rw [← dist_eq_norm]
    exact hforcing u hu

/-- One rate and one prefactor for the original joint trajectory, uniformly
over the indicated range of starting data. -/
theorem joint_exponential_bound (h : Balanced T c) (hβ : 0 < (β : ℝ))
    (R : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ C > (0 : ℝ), ∀ z : ℝ → Valuation S × Valuation S, IsJointTrajectoryOn T β z (Ici 0) →
      dist (z 0).1 (fun _ => c) ≤ R → (∀ s, d₀ ≤ (z 0).2 s) → ∀ t ≥ 0,
      dist (z t) ((fun _ => c),propensity T β (fun _ => c)) ≤
        C * exp (-(1/2*t)) * dist (z 0) ((fun _ => c),propensity T β (fun _ => c)) := by
  let := T.support.nonempty_class
  obtain ⟨d,hd,L,hL,hb⟩ := h.joint_bounds β R hd₀
  obtain ⟨K,hK,he⟩ := dist_of_energy (S := S) hβ c R hd
  refine ⟨K + 1 + 2*L*K,by positivity,?_⟩
  intro z hz hv hx t ht
  let p := fun _ : S => c
  let x := propensity T β p
  let D := dist (z 0) (p,x)
  have hD : 0 ≤ D := dist_nonneg
  have hval : dist (z 0).1 p ≤ D := le_max_left _ _
  have hfreq : dist (z 0).2 x ≤ D := le_max_right _ _
  have hvb (u : ℝ) (hu : 0 ≤ u) : dist (z u).1 p ≤ K * exp (-(1/2*u)) * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hval (by positivity))
    apply he _ (z u).2 _ (z 0).2 _ (hb z hz hv hx u hu).1 (hz.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)).2 hv
    rw [show 2 * -(1/2*u) = -u by ring]
    exact h.joint_energy_le hz hu
  have hf (u : ℝ) (hu : 0 ≤ u) :
      dist (propensity T β (z u).1) x ≤ L * K * D * exp (-(1/2*u)) := by
    refine (hb z hz hv hx u hu).2.trans ?_
    exact (mul_le_mul_of_nonneg_left (hvb u hu) hL).trans_eq (by ring)
  rw [Prod.dist_eq]
  apply max_le
  · apply (hvb t ht).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hL hK.le]) (exp_pos _).le) hD
  · calc
      _ ≤ exp (-(1/2*t)) * (dist (z 0).2 x + 2*(L*K*D)) := frequency_error hz (by positivity) hf ht
      _ ≤ exp (-(1/2*t)) * (D + 2*(L*K*D)) := by gcongr
      _ = (1 + 2*L*K) * exp (-(1/2*t)) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le) hD

end CQL.Balanced
