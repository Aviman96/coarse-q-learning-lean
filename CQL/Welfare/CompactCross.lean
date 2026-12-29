module

public import CQL.Examples.RobustCrossField
public import CQL.Welfare.RobustPhysical
import Mathlib.Tactic.Linarith

/-!
# Strict welfare crossings on a compact joint chain set

December 24, Main Corollary 2 and F.3, (F.5) and lines 6309–6318.
We replace periodicity by exclusion of the joint equilibrium and use
the internal chain transitivity already supplied by Proposition A.5.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace CQL.Cycling.Robust

variable {S : Type*} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {θ : Θ} {β : Sensitivity} {e : S ≃ Classes} {K : Set (Valuation S × Valuation S)}
  {v : Valuation S}

/-- On the limiting plane the equilibrium shares determine both original
coordinates, including the propensity vector in the original labels. -/
theorem joint_eq_of_project (h : TableRelabel U θ.tree e)
    (hk : HasCompactJointOrbits U β K) (hv : IsSVE U β v) {z} (hz : z ∈ K)
    (hp : θ.project (TableRelabel.state e z) = shares β (v ∘ e.symm)) :
    z = (v, propensity U β v) := by
  have H := h.compact_orbits hk
  have hm := mem_image_of_mem (TableRelabel.state e) hz
  apply TableRelabel.state_injective e
  apply Prod.ext
  · rw [← θ.values_project H hm, hp, ← (θ.sve_iff β _).mp ((h.sve_iff β v).mp hv)]
    rfl
  · rw [← θ.freq_project (H.domain hm), hp, ← θ.propensity_eq]
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    change propensity θ.tree β (v ∘ e.symm) (e j) = propensity U β v (e.symm (e j))
    rw [h.propensity_eq, e.symm_apply_apply]

/-- At fixed first coordinate, historical welfare increases strictly with
the second. The two witnesses may lie on different complete trajectories. -/
theorem chain_straddle (hvw : θ.w < θ.v) (hwz : θ.w < θ.z) (hb : 0 < β)
    (h : TableRelabel U θ.tree e) (hK : IsJointChainSet U β K)
    (hu : ∃! V, IsSVE θ.tree β V) (hv : IsSVE U β v)
    (hn : (v, propensity U β v) ∉ K) :
    (∃ x ∈ K, welfareStatistic x < welfare U (logitProfile U.support β v)) ∧
    ∃ y ∈ K, welfare U (logitProfile U.support β v) < welfareStatistic y := by
  let V := v ∘ e.symm
  let P := θ.project ∘ TableRelabel.state e
  have he : IsSVE θ.tree β V := (h.sve_iff β v).mp hv
  have hk := HasCompactJointOrbits.of_invariant hK.compact hK.domain hK.invariant
  have avoid : ∀ z ∈ K, P z ≠ shares β V := by
    intro z hz hp
    exact hn ((joint_eq_of_project h hk hv hz hp) ▸ hz)
  obtain ⟨⟨x,hx,hx₁,hx₂⟩,y,hy,hy₁,hy₂⟩ :=
    (θ.planar_observation hvw hb h hK).straddle (θ.field_lipschitz β).continuousOn
      (fun _ hq => θ.first_strictAnti hvw hb hq)
      (fun _ _ hz => θ.eq_shares_of_zero (V := V) (fun _ hV => hu.unique hV he) hz) avoid
  have hist (z) (hz : z ∈ K) : welfareStatistic z = θ.H (P z) :=
    (TableRelabel.statistic_eq e z).symm.trans
      (θ.welfare_eq (h.compact_orbits hk) (mem_image_of_mem _ hz))
  have stat : welfare U (logitProfile U.support β v) = θ.H (shares β V) :=
    (h.logit_welfare_eq β v).trans (θ.expected_eq β (V, 0))
  have lt (p q : ℝ × ℝ) (h₁ : p.1 = q.1) (h₂ : p.2 < q.2) : θ.H p < θ.H q := by
    rw [θ.H_affine p, θ.H_affine q, h₁]
    have epos : 0 < θ.e := sub_pos.mpr hwz
    linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos θ.b_pos epos)]
  refine ⟨⟨x,hx,?_⟩,y,hy,?_⟩
  · rw [hist x hx,stat]
    exact lt _ _ hx₁ hx₂
  · rw [hist y hy,stat]
    exact lt _ _ hy₁.symm hy₂

/-- F.3 along a single path whose joint cluster set avoids the equilibrium. -/
theorem chain_limit_order (hg : θ.Good) (hb : 0 < β) (h : TableRelabel U θ.tree e)
    {y : ℕ → Valuation S × Valuation S} {r : ℕ → ℝ}
    (hy : WelfareAccumulation U β y r)
    (hc : InternallyChainTransitive (jointFlow U β) (subsequentialLimits y))
    (hu : ∃! V, IsSVE θ.tree β V) (hv : IsSVE U β v)
    (hn : (v, propensity U β v) ∉ subsequentialLimits y) :
    liminf r atTop < welfare U (logitProfile U.support β v) ∧
      welfare U (logitProfile U.support β v) < limsup r atTop ∧
      limsup r atTop < θ.avoid ∧ θ.avoid < coarseWelfare U := by
  have hk : IsJointChainSet U β (subsequentialLimits y) :=
    ⟨hy.nonempty,hy.compact,hy.subset_domain,hy.invariant,hc⟩
  obtain ⟨⟨x,hx,hlo⟩,z,hz,hhi⟩ := chain_straddle hg.2.2.1 hg.2.1 hb h hk hu hv hn
  exact ⟨lt_of_le_of_lt (hy.minimum.2 (mem_image_of_mem _ hx)) hlo,
    lt_of_lt_of_le hhi (hy.maximum.2 (mem_image_of_mem _ hz)), limit_ceiling hg h hy⟩

end CQL.Cycling.Robust
