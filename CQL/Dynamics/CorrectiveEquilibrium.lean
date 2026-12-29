module

public import CQL.Dynamics.CorrectiveAssessment
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness under corrective feedback

Theorem D.2, Appendix D, lines 1853–1892 (physical PDF p. 70).
A damped self-map is a strict contraction on the closed payoff box.
This argument also applies when the box has collapsed coordinates.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

/-- Source D.2. Every fixed point belongs to the complete payoff box. -/
theorem CovarianceOnBox.existsUnique_isSVE (hcov : CovarianceOnBox T β) :
    ∃! v : Valuation S, IsSVE T β v := by
  let k := assessmentDamping T β
  have hk : 0 ≤ k := assessmentDamping_nonneg T β
  have hd : 0 < k+1 := by linarith
  let H (v : Valuation S) := (k+1)⁻¹ • shiftedAssessment T β v
  have hform (v : Valuation S) (i : S) : H v i = (k*v i + assessment T β v i)/(k+1) := by
    change (k+1)⁻¹*(k*v i + assessment T β v i) = _
    rw [inv_mul_eq_div]
  have hmap : MapsTo H (payoffBox T) (payoffBox T) := by
    intro v hv
    have hg := assessment_mem_payoffBox T β v
    constructor
    · intro i
      rw [hform,le_div_iff₀ hd]
      nlinarith only [hg.1 i,mul_le_mul_of_nonneg_left (hv.1 i) hk]
    · intro i
      rw [hform,div_le_iff₀ hd]
      nlinarith only [hg.2 i,mul_le_mul_of_nonneg_left (hv.2 i) hk]
  let f : payoffBox T → payoffBox T := hmap.restrict H _ _
  let C : NNReal := ⟨k/(k+1),div_nonneg hk hd.le⟩
  have hcon : ContractingWith C f := by
    refine ⟨(show k/(k+1)<1 from (div_lt_one hd).mpr (by linarith)),LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (H u.val) (H v.val) ≤ k/(k+1)*dist u.val v.val
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(k+1)⁻¹ • shiftedAssessment T β u.val - (k+1)⁻¹ • shiftedAssessment T β v.val‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    calc
      _ ≤ (k+1)⁻¹*(k*‖u.val-v.val‖) := mul_le_mul_of_nonneg_left
        (hcov.shifted_norm_sub_le u.property v.property) (inv_nonneg.mpr hd.le)
      _ = _ := by ring
  let : Nonempty (payoffBox T) := ⟨assessment T β 0,assessment_mem_payoffBox T β 0⟩
  let : CompleteSpace (payoffBox T) := (isClosed_Icc : IsClosed (payoffBox T)).isComplete.completeSpace_coe
  have hiff (v : payoffBox T) : Function.IsFixedPt f v ↔ IsSVE T β v.val := by
    constructor
    · intro hv
      have he : H v.val = v.val := congrArg Subtype.val hv
      funext i
      have hi := congrFun he i
      rw [hform,div_eq_iff hd.ne'] at hi
      linarith
    · intro hv
      apply Subtype.ext
      funext i
      change H v.val i = v.val i
      rw [hform,div_eq_iff hd.ne',← (show v.val = assessment T β v.val from hv)]
      ring
  refine ⟨(hcon.fixedPoint f).val,(hiff _).mp hcon.fixedPoint_isFixedPt,fun v hv => ?_⟩
  have hvb : v ∈ payoffBox T := (show v = assessment T β v from hv) ▸ assessment_mem_payoffBox T β v
  exact congrArg Subtype.val (hcon.fixedPoint_unique ((hiff ⟨v,hvb⟩).mpr hv))

end CQL
