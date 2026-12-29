module

public import CQL.Dynamics.FrequencyFilter
public import CQL.Dynamics.SmoothFields

/-!
# Compact containment of joint solutions

Appendix A, Lemma A.2, lines 188–197 (PDF p. 49).
For fixed initial data the compact set below traps every existing finite-window
ambient solution and lies entirely in the open domain of smoothness.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private theorem coordinate_le_one_of_positiveSimplex {x : Valuation S} (hx : x ∈ positiveSimplex S)
    (s : S) : x s ≤ 1 :=
  (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => (hx.1 i).le) (Finset.mem_univ s)).trans_eq hx.2

/-- The valuation hull and a closed frequency box with strictly positive coordinate floors
give an ambient compact trapping set independent of the lifespan. -/
theorem exists_compact_joint_trapping_set (T : ReducedTree S) (β : Sensitivity)
    (v₀ : Valuation S) (x₀ : PositiveSimplex S) :
    ∃ K : Set (Valuation S × Valuation S),
      IsCompact K ∧ (v₀, x₀.val) ∈ K ∧ K ⊆ univ ×ˢ positiveFrequencyDomain S ∧
      ∀ (b : ℝ) (z : ℝ → Valuation S × Valuation S), z 0 = (v₀, x₀.val) →
        IsIntegralCurveOn z (fun _ => jointDrift T β) (Icc 0 b) → MapsTo z (Icc 0 b) K := by
  obtain ⟨ℓ, hpos, hfloor⟩ := exists_propensity_floor T β v₀
  let Kx : Set (Valuation S) := Icc (fun s => min (x₀.val s) (ℓ s)) (fun _ => 1)
  refine ⟨valuationTrappingBox T v₀ ×ˢ Kx, (isCompact_valuationTrappingBox T v₀).prod isCompact_Icc,
    ⟨mem_valuationTrappingBox T v₀, fun _ => min_le_left _ _, coordinate_le_one_of_positiveSimplex x₀.property⟩,
    ?_, ?_⟩
  · intro z hz
    exact ⟨mem_univ _, mem_positiveFrequencyDomain.mpr fun s =>
      (lt_min (x₀.property.1 s) (hpos s)).trans_le (hz.2.1 s)⟩
  · intro b z hzero hz
    have hinit : (z 0).2 ∈ positiveSimplex S := hzero ▸ x₀.property
    have hmodel : IsJointTrajectoryOn T β z (Icc 0 b) :=
      ⟨jointDrift_mapsTo_jointStateDomain hinit hz, hz⟩
    intro t ht
    refine ⟨by simpa only [hzero] using hmodel.mapsTo_valuationTrappingBox ht, ?_,
      coordinate_le_one_of_positiveSimplex (hmodel.1 ht).2⟩
    intro s
    have hbound : ∀ v ∈ valuationTrappingBox T (z 0).1, ℓ s ≤ propensity T β v s := by
      rw [hzero]
      exact fun v hv => hfloor v hv s
    simpa only [hzero] using (hmodel.frequency_lower_bounds ht s hbound).2

end CQL
