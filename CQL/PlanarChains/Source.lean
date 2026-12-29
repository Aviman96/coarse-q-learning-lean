module

public import CQL.PlanarChains.Barrier

/-!
# An internally chain transitive set meeting a source is a singleton

Choose nested sublevels of a positive definite quadratic form. Large
negative times divide its value by at least two on existing segments
starting in the outer sublevel. An arbitrary second point can be
excluded by shrinking both levels.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}

theorem Internal.singleton (h : Internal D F K Φ) (R : PlanarSource.Repeller F e)
    (he : e ∈ K) : K = {e} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr he)
  intro x hx
  change x = e
  by_contra hn
  let V : Plane → ℝ := fun q => R.P.value (q-e)
  have hc : Continuous V := R.P.continuous_value.comp (continuous_id.sub continuous_const)
  have hv : 0 < V x := R.P.value_pos (sub_ne_zero.mpr hn)
  let d := min R.ε (V x)
  have hd : 0 < d := lt_min R.pos hv
  let A := K ∩ {z | V z ≤ d/2}
  let B := {z | V z < d}
  have ha : IsCompact A := h.compact.inter_right (isClosed_le hc continuous_const)
  have hi : A ⊆ interior B := by
    rw [(show IsOpen B from isOpen_lt hc continuous_const).interior_eq]
    exact fun _ hz => hz.2.trans_lt (half_lt_self hd)
  have hm : e ∈ A :=
    ⟨he,by change R.P.value (e-e) ≤ d/2; rw [sub_self,R.P.value_zero]; exact (half_pos hd).le⟩
  have ht := one_div_pos.mpr R.P.rate_pos
  have hs : K ⊆ B := by
    refine h.barrier (σ := -1) (Or.inr rfl) ht ha hi ?_ he hm
    rintro a _ hab b hbk s htime ⟨f,h₀,h₁,_,hf⟩
    have hneg : s ≤ 0 := by linarith
    rw [uIcc_of_ge hneg] at hf
    have hle : R.P.value (f 0-e) < R.ε := by
      rw [h₀]
      exact lt_of_lt_of_le (show V a < d from hab) (min_le_left _ _)
    have hbound := R.backward_bound hneg hf hle
    rw [h₀,h₁] at hbound
    have htime' : 1 ≤ R.P.rate * (0-s) := by
      rw [mul_comm]
      apply (div_le_iff₀ R.P.rate_pos).mp
      linarith
    have hg : 2 ≤ Real.exp (R.P.rate * (0-s)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    refine ⟨hbk,?_⟩
    change V b ≤ d/2
    by_contra! hbad
    have hp : 0 < V b := (half_pos hd).trans hbad
    have he' : 2 * V b ≤ V a := (mul_le_mul_of_nonneg_right hg hp.le).trans hbound
    change V a < d at hab
    linarith
  exact (min_le_right R.ε (V x)).not_gt (hs hx)

end CQL.PlanarChains
