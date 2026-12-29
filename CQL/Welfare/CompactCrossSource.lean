module

public import CQL.Welfare.CompactCross
public import CQL.Examples.RobustFocus
import Mathlib.Tactic.Linarith

/-!
# A repelling planar equilibrium is isolated in each joint chain set

December 24, E.2 steps 4–5 and F.3. Apply the scalar chain barrier
directly to minus the energy of the observed displacement. The original
joint ODE need not repel in directions transverse to the limiting plane.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

variable {S : Type*} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {θ : Θ} {β : Sensitivity} {e : S ≃ Classes} {K : Set (Valuation S × Valuation S)}
  {v : Valuation S} {ε : ℝ}

/-- The radius may depend on the field and the equilibrium. A level no
higher than the energy at the proposed second point is enough. -/
theorem RepellingLevel.chain_eq {P : (Valuation S × Valuation S) → ℝ × ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (h : RepellingLevel F p ε)
    (hK : IsJointChainSet U β K) (hc : ContinuousOn P K)
    (hd : ∀ z ∈ K, ∀ t, HasDerivAt (fun s => P (hK.orbit z s)) (F (P (hK.orbit z t))) t)
    {z} (hz : z ∈ K) (he : P z = p) : ∀ y ∈ K, P y = p := by
  let f (u : Valuation S × Valuation S) := -planarEnergy (P u - p)
  let g (u : Valuation S × Valuation S) := -energySlope (P u - p) (F (P u))
  have cf : ContinuousOn f K := ((continuous_energy p).comp_continuousOn hc).neg
  have rate : hK.HasRate f g := by
    intro u hu t
    have H := energy_hasDerivWithinAt p ((hd u hu t).hasDerivWithinAt (s := univ))
    exact (H.hasDerivAt univ_mem).neg
  intro y hy
  by_contra hne
  let c := min ε (planarEnergy (P y - p))
  have cp : 0 < c := lt_min h.pos (energy_pos (sub_ne_zero.mpr hne))
  have sign : ∀ u ∈ K, f u = -c → g u < 0 := by
    intro u _ hu
    have eq : planarEnergy (P u - p) = c := neg_inj.mp hu
    exact neg_neg_of_pos ((cp.trans_eq eq.symm).trans_le
      (h.expands _ (eq.le.trans (min_le_left _ _))))
  have contra := rate.sublevel cf sign hy (neg_le_neg (min_le_right _ _)) hz
  have fz : f z = 0 := by simp [f,he,planarEnergy]
  rw [fz] at contra
  exact (neg_lt_zero.mpr cp).not_ge contra

/-- The equilibrium point in the original labels projects to the canonical
shares. This identity uses the historical propensity vector. -/
theorem project_joint_point (h : TableRelabel U θ.tree e) (β : Sensitivity) (v : Valuation S) :
    θ.project (TableRelabel.state e (v, propensity U β v)) = shares β (v ∘ e.symm) := by
  have eq : TableRelabel.state e (v, propensity U β v) =
      (v ∘ e.symm, θ.freq (shares β (v ∘ e.symm))) := by
    refine Prod.ext rfl ?_
    rw [← θ.propensity_eq]
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    change propensity U β v (e.symm (e j)) = propensity θ.tree β (v ∘ e.symm) (e j)
    rw [h.propensity_eq, e.symm_apply_apply]
  rw [eq]
  generalize shares β (v ∘ e.symm) = p
  apply Prod.ext
  · change θ.a * p.1 / θ.a = p.1
    exact mul_div_cancel_left₀ _ θ.a_pos.ne'
  · change (θ.c + θ.b * p.2 - θ.c) / θ.b = p.2
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ θ.b_pos.ne']

/-- No second point of a joint chain set can accompany a planar source.
The conclusion holds even if other equilibria exist elsewhere. -/
theorem chain_eq_singleton_of_mem (h : TableRelabel U θ.tree e)
    (hK : IsJointChainSet U β K) (hv : IsSVE U β v)
    (hr : RepellingLevel (θ.field β) (shares β (v ∘ e.symm)) ε)
    (hm : (v, propensity U β v) ∈ K) : K = {(v, propensity U β v)} := by
  let P := θ.project ∘ TableRelabel.state e
  have hk := HasCompactJointOrbits.of_invariant hK.compact hK.domain hK.invariant
  have hc : ContinuousOn P K :=
    (θ.continuous_project.comp (TableRelabel.state_continuous e)).continuousOn
  have hd (z) (hz : z ∈ K) (t : ℝ) :
      HasDerivAt (fun s => P (hK.orbit z s)) (θ.field β (P (hK.orbit z t))) t :=
    θ.field_deriv (h.compact_orbits hk) (h.complete_trajectory (hK.orbit_spec hz).2.2)
      (fun s => mem_image_of_mem _ ((hK.orbit_spec hz).2.1 s)) t
  have he := hr.chain_eq hK hc hd hm (project_joint_point h β v)
  exact Set.Subset.antisymm (fun y hy => mem_singleton_iff.mpr
    (joint_eq_of_project h hk hv hy (he y hy))) (singleton_subset_iff.mpr hm)

/-- On a compactly contained sequence with the A.5 chain property, even
one returning subsequence forces convergence of the whole joint state. -/
theorem joint_mem_iff_tendsto (h : TableRelabel U θ.tree e) (hv : IsSVE U β v)
    (hr : RepellingLevel (θ.field β) (shares β (v ∘ e.symm)) ε)
    {y : ℕ → Valuation S × Valuation S} (hk : IsJointChainSet U β (subsequentialLimits y))
    (hK : IsCompact K) (hy : ∀ n, y n ∈ K) :
    (v, propensity U β v) ∈ subsequentialLimits y ↔
      Tendsto y atTop (𝓝 (v, propensity U β v)) := by
  refine ⟨fun hm => ?_, fun ht => ⟨id,strictMono_id,ht⟩⟩
  have he := chain_eq_singleton_of_mem h hk hv hr hm
  apply hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hy)
  intro z _ hz
  have hm' := mem_subsequentialLimits_iff_mapClusterPt.mpr hz
  rw [he] at hm'
  exact mem_singleton_iff.mp hm'

end CQL.Cycling.Robust
