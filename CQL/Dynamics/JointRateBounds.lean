module

public import CQL.Dynamics.FrequencyFilter
import Mathlib.Tactic.Linarith

/-!
# Adjustment rates of the joint harmonic dynamics

Theorem D.2, Appendix lines 1891–1908 and 1948–1954, physical PDF page 71.
The propensity floor is uniform across a specified compact valuation set.
The frequency filter propagates a positive initial frequency floor, giving
uniform bounds on the actual coordinate rates Λₛ(v)/xₛ.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Select both rate constants before choosing a trajectory in the common compact set. -/
theorem exists_jointRate_bounds_on_isCompact (T : ReducedTree S) (β : Sensitivity)
    {H : Set (Valuation S)} (hH : IsCompact H) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ a > 0, ∃ A > 0, ∀ z : ℝ → Valuation S × Valuation S,
      IsJointTrajectoryOn T β z (Ici 0) → (∀ t ≥ 0, (z t).1 ∈ H) →
      (∀ s, d₀ ≤ (z 0).2 s) → ∀ t ≥ 0, ∀ s,
        a ≤ propensity T β (z t).1 s / (z t).2 s ∧
          propensity T β (z t).1 s / (z t).2 s ≤ A := by
  let := T.support.nonempty_class
  choose f hf hfBound using fun s => exists_pos_le_propensity_on_isCompact T β s hH
  let a := Finset.univ.inf' Finset.univ_nonempty f
  have ha : 0 < a := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun s _ => hf s
  have hforcing (v : Valuation S) (hv : v ∈ H) (s : S) : a ≤ propensity T β v s :=
    (Finset.inf'_le f (Finset.mem_univ s)).trans (hfBound s v hv)
  let d := min d₀ a
  have hd : 0 < d := lt_min hd₀ ha
  refine ⟨a, ha, 1/d, one_div_pos.mpr hd, ?_⟩
  intro z hz hpath hinit t ht s
  have hw := hz.2.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  have hp : Continuous (fun v => propensity T β v s) :=
    continuous_iff_continuousAt.mpr fun v => (hasFDerivAt_propensity_coord T β v s).continuousAt
  have hfPath := hp.comp_continuousOn (continuous_fst.comp_continuousOn hw.continuousOn)
  have hxFloor : d ≤ (z t).2 s :=
    (min_le_min_right a (hinit s)).trans ((relaxation_lower_bounds
      (fun j hj => (jointTrajectory_deriv_coords hw hj s).2) hfPath
      (fun j hj => hforcing _ (hpath j hj.1) s) (t := t) ⟨ht, le_rfl⟩).2)
  have hx := (hz.1 ht).2
  have hxOne : (z t).2 s ≤ 1 :=
    (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => (hx.1 i).le) (Finset.mem_univ s)).trans_eq hx.2
  constructor
  · apply (le_div_iff₀ (hx.1 s)).2
    exact (mul_le_of_le_one_right ha.le hxOne).trans (hforcing _ (hpath t ht) s)
  · apply (div_le_iff₀ (hx.1 s)).2
    calc
      propensity T β (z t).1 s ≤ 1 := propensity_le_one T β _ s
      _ = (1/d)*d := (one_div_mul_cancel hd.ne').symm
      _ ≤ (1/d)*(z t).2 s := mul_le_mul_of_nonneg_left hxFloor (one_div_pos.mpr hd).le

/-- Any coordinate box containing the initial valuation and K contains the A.2 trapping box. -/
theorem valuationTrappingBox_subset_Icc (T : ReducedTree S) {l u v : Valuation S}
    (hK : payoffBox T ⊆ Icc l u) (hv : v ∈ Icc l u) : valuationTrappingBox T v ⊆ Icc l u := by
  have hLU : payoffMin T ≤ payoffMax T := fun s => payoffMin_le_max T s
  have hl := (hK (show payoffMin T ∈ payoffBox T from ⟨le_rfl, hLU⟩)).1
  have hu := (hK (show payoffMax T ∈ payoffBox T from ⟨hLU, le_rfl⟩)).2
  intro w hw
  exact ⟨fun s => (le_min (hv.1 s) (hl s)).trans (hw.1 s),
    fun s => (hw.2 s).trans (max_le (hv.2 s) (hu s))⟩

/-- In an enclosing box only initial membership is needed. Both constants hold
for all the indicated starts and all times. -/
theorem exists_jointRate_bounds_on_box (T : ReducedTree S) (β : Sensitivity)
    {l u : Valuation S} (hK : payoffBox T ⊆ Icc l u) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ a > 0, ∃ A > 0, ∀ z : ℝ → Valuation S × Valuation S,
      IsJointTrajectoryOn T β z (Ici 0) → (z 0).1 ∈ Icc l u →
      (∀ s, d₀ ≤ (z 0).2 s) → ∀ t ≥ 0, ∀ s,
        a ≤ propensity T β (z t).1 s / (z t).2 s ∧
          propensity T β (z t).1 s / (z t).2 s ≤ A := by
  obtain ⟨a, ha, A, hA, h⟩ :=
    exists_jointRate_bounds_on_isCompact T β (show IsCompact (Icc l u) from isCompact_Icc) hd₀
  refine ⟨a, ha, A, hA, fun z hz hv hx => h z hz (fun t ht => ?_) hx⟩
  have hw : IsJointTrajectoryOn T β z (Icc 0 t) := ⟨fun _ hj => hz.1 hj.1, hz.2.mono Icc_subset_Ici_self⟩
  exact valuationTrappingBox_subset_Icc T hK hv (hw.mapsTo_valuationTrappingBox (x := t) ⟨ht, le_rfl⟩)

/-- Every joint state with positive unit-mass frequency has a neighborhood
with common lower and upper rates along every forward trajectory starting there. -/
theorem exists_jointRate_bounds_near (T : ReducedTree S) (β : Sensitivity)
    (p : Valuation S × Valuation S) (hp : p ∈ jointStateDomain S) :
    ∃ ρ > 0, ∃ a > 0, ∃ A > 0, ∀ z : ℝ → Valuation S × Valuation S,
      IsJointTrajectoryOn T β z (Ici 0) → dist (z 0) p < ρ → ∀ t ≥ 0, ∀ s,
        a ≤ propensity T β (z t).1 s / (z t).2 s ∧
          propensity T β (z t).1 s / (z t).2 s ≤ A := by
  let := T.support.nonempty_class
  let d := Finset.univ.inf' Finset.univ_nonempty p.2 / 2
  have hd : 0 < d := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun s _ => hp.2.1 s)
  let l : Valuation S := fun s => min (payoffMin T s) (p.1 s - 1)
  let u : Valuation S := fun s => max (payoffMax T s) (p.1 s + 1)
  have hK : payoffBox T ⊆ Icc l u := fun v hv =>
    ⟨fun s => (min_le_left _ _).trans (hv.1 s), fun s => (hv.2 s).trans (le_max_left _ _)⟩
  obtain ⟨a, ha, A, hA, h⟩ := exists_jointRate_bounds_on_box T β hK hd
  refine ⟨min 1 d, lt_min one_pos hd, a, ha, A, hA, ?_⟩
  intro z hz hnear
  have hval : dist (z 0).1 p.1 ≤ (1 : ℝ) :=
    (le_max_left _ _).trans (hnear.le.trans (min_le_left _ _))
  have hfreq : dist (z 0).2 p.2 ≤ d :=
    (le_max_right _ _).trans (hnear.le.trans (min_le_right _ _))
  have hcoord (s : S) : |(z 0).1 s - p.1 s| ≤ 1 := (dist_le_pi_dist _ _ s).trans hval
  apply h z hz
  · exact ⟨fun s => (min_le_right _ _).trans (by linarith [(abs_le.mp (hcoord s)).1]),
      fun s => (le_max_right _ _).trans' (by linarith [(abs_le.mp (hcoord s)).2])⟩
  · intro s
    have herr : |(z 0).2 s - p.2 s| ≤ d := (dist_le_pi_dist _ _ s).trans hfreq
    have hmin := Finset.inf'_le p.2 (Finset.mem_univ s)
    dsimp [d] at *
    linarith [(abs_le.mp herr).1]

end CQL
