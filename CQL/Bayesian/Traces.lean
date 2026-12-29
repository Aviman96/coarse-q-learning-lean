module

public import CQL.Bayesian.Plan

/-!
# Limit of the posterior mean under eventual agreement

A finite prefix can change both counts and reward totals. It contributes
a finite constant to each, which disappears on division by calendar time.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Set Filter
open scoped Topology

theorem limit_sum_change {f g : ℕ → ℝ} (h : f =ᶠ[atTop] g) {v : ℝ}
    (ht : Tendsto (fun n => (∑ k ∈ Finset.range n, g k) / (n:ℝ)) atTop (𝓝 v)) (c : ℝ) :
    Tendsto (fun n => (c + ∑ k ∈ Finset.range n, f k) / (n:ℝ)) atTop (𝓝 v) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C := (∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, g k
  have he (n : ℕ) (hn : N ≤ n) : ∑ k ∈ Finset.range n, f k =
      C + ∑ k ∈ Finset.range n, g k := by
    induction n,hn using Nat.le_induction with
    | base => exact (sub_add_cancel _ _).symm
    | succ n hn ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,hN n hn,add_assoc]
  have hc : Tendsto (fun n : ℕ => (c+C)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hc.add ht
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [he n hn,← add_div,add_assoc]

namespace Model
variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {T : ReducedTree S} {D : Model T Y}
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}
    {x : ℕ → Draw α Y} {a : S → Y → ℝ} {u : ℕ → S}

theorem Typical.learn (hx : D.Typical σ x) (ha : PositiveShapes a)
    (hu : u =ᶠ[atTop] intended x) :
    Tendsto (D.values a x u) atTop (𝓝 (D.value σ)) := by
  refine tendsto_pi_nhds.mpr fun s => ?_
  have hd : Tendsto (fun n => (shapeMass a s + visitsTo u s n)/(n : ℝ)) atTop
      (𝓝 (selectionMass T σ s)) := by
    apply limit_sum_change (g := fun k => hit s (x k)) _ (hx.counts s)
    filter_upwards [hu] with k hk
    rw [hk]
    rfl
  have he : Tendsto (fun n => (shapeMass a s * prediction D.reward a s +
      paidTo D.reward x u s n)/(n : ℝ)) atTop (𝓝 (D.value σ s * selectionMass T σ s)) := by
    apply limit_sum_change (g := fun k => D.receipt s (x k)) _ (hx.earnings s)
    filter_upwards [hu] with k hk
    rw [hk]
    rfl
  have ht := he.div hd (D.selected σ s).ne'
  rw [mul_div_cancel_right₀ _ (D.selected σ s).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [D.values_eq ha,div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne')]

end Model
end CQL.Bayesian
