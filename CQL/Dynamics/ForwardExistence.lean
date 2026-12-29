module

public import CQL.Dynamics.CompactContainment
public import CQL.Math.CompactContinuation

/-!
# Global forward well-posedness of the normalized and joint systems

Appendix A, Lemma A.2, lines 163–197 (PDF pp. 48–49).
Apply compact continuation separately to the two fields. A joint solution of the
ambient equation started in the frequency simplex retains the simplex on each window.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Lemma A.2.p1 for the normalized system, including valuations outside the payoff box. -/
theorem exists_unique_normalized_forward (T : ReducedTree S) (β : Sensitivity) (v₀ : Valuation S) :
    ∃ v : ℝ → Valuation S, v 0 = v₀ ∧ IsNormalizedTrajectoryOn T β v (Ici 0) ∧
      ∀ w : ℝ → Valuation S, w 0 = v₀ → IsNormalizedTrajectoryOn T β w (Ici 0) →
        EqOn w v (Ici 0) := by
  apply exists_unique_forward_of_compact (normalizedDrift T β) (valuationTrappingBox T v₀) v₀
    (isCompact_valuationTrappingBox T v₀) (mem_valuationTrappingBox T v₀)
  · exact fun _ _ => (contDiff_normalizedDrift T β).contDiffAt.of_le (by simp)
  · intro b _ v hzero hv
    rw [← hzero]
    exact IsNormalizedTrajectoryOn.mapsTo_valuationTrappingBox hv

/-- Lemma A.2.p1 for the asynchronous joint system. Both existence and uniqueness are
on forward time, with arbitrary strictly positive, unit-sum initial frequency. -/
theorem exists_unique_joint_forward (T : ReducedTree S) (β : Sensitivity)
    (v₀ : Valuation S) (x₀ : PositiveSimplex S) :
    ∃ z : ℝ → Valuation S × Valuation S, z 0 = (v₀, x₀.val) ∧ IsJointTrajectoryOn T β z (Ici 0) ∧
      ∀ w : ℝ → Valuation S × Valuation S, w 0 = (v₀, x₀.val) → IsJointTrajectoryOn T β w (Ici 0) →
        EqOn w z (Ici 0) := by
  obtain ⟨K, hcompact, hinit, hpos, htrap⟩ := exists_compact_joint_trapping_set T β v₀ x₀
  have hregular (y : Valuation S × Valuation S) (hy : y ∈ K) : ContDiffAt ℝ 1 (jointDrift T β) y :=
    ((contDiffOn_jointDrift T β).contDiffAt
      ((isOpen_univ.prod (isOpen_positiveFrequencyDomain S)).mem_nhds (hpos hy))).of_le (by simp)
  obtain ⟨z, hz, hode, hu⟩ := exists_unique_forward_of_compact (jointDrift T β) K (v₀, x₀.val)
    hcompact hinit hregular (fun b _ w => htrap b w)
  refine ⟨z, hz, ⟨?_, hode⟩, fun w hw hwd => hu w hw hwd.2⟩
  intro t ht
  have hsimplex : (z 0).2 ∈ positiveSimplex S := hz ▸ x₀.property
  exact jointDrift_mapsTo_jointStateDomain hsimplex (hode.mono
    (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self))
    ⟨ht, le_rfl⟩

end CQL
