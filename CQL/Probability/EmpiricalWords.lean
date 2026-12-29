module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-! December 24, Appendix A.10, lines 2489–2498 and 2509–2515,
physical pp. 57–58. Approximate a convex combination by integer
multiplicities and include an arbitrary fixed prior in the average. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Probability
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arrange finitely many copies of each letter in a finite word. -/
private theorem word_of_counts {ι : Type*} [Fintype ι] (f : J → E) (letters : ι → J)
    (k : ι → ℕ) :
    ∃ word : Fin (∑ i, k i) → J, ∑ j, f (word j) = ∑ i, (k i : ℝ) • f (letters i) := by
  let e : (Σ i, Fin (k i)) ≃ Fin (∑ i, k i) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin])
  refine ⟨fun j => letters (e.symm j).1, ?_⟩
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Floor multiplicities divided by a common scale tend to the original
weights. The actual word length is their sum, which need not equal the scale. -/
private theorem floor_totals {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (z : ι → E) (χ : ℝ) (a : E) :
    let k := fun (x : ℝ) (i : ι) => ⌊p i * x⌋₊
    let n := fun x => ∑ i, k x i
    Tendsto n atTop atTop ∧
    Tendsto (fun x => (χ + n x)⁻¹ • (a + ∑ i, (k x i : ℝ) • z i))
      atTop (𝓝 (∑ i, p i • z i)) := by
  let k := fun (x : ℝ) (i : ι) => ⌊p i * x⌋₊
  let n := fun x => ∑ i, k x i
  have hc (i : ι) : Tendsto (fun x => (k x i : ℝ) / x) atTop (𝓝 (p i)) :=
    tendsto_nat_floor_mul_div_atTop (hp i)
  have hn : Tendsto (fun x => (n x : ℝ) / x) atTop (𝓝 1) := by
    simpa only [n, Nat.cast_sum, Finset.sum_div, hs] using
      (tendsto_finsetSum Finset.univ fun i _ => hc i)
  have htop : Tendsto (fun x => (n x : ℝ)) atTop atTop := by
    refine (hn.pos_mul_atTop one_pos tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_mul_cancel₀ _ hx.ne'
  have hd : Tendsto (fun x => (χ + n x) / x) atTop (𝓝 1) := by
    simpa only [add_div, id_eq, zero_add] using (tendsto_id.const_div_atTop χ).add hn
  have hw (i : ι) : Tendsto (fun x => (k x i : ℝ) / (χ + n x)) atTop (𝓝 (p i)) := by
    have hr := (hc i).div hd one_ne_zero
    rw [div_one] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_div_div_cancel_right₀ hx.ne' _ _
  have ha : Tendsto (fun x => (χ + n x)⁻¹ • a) atTop (𝓝 (0 : E)) := by
    simpa only [Function.comp_def, zero_smul] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop χ htop)).smul
        (tendsto_const_nhds (x := a))
  refine ⟨(tendsto_natCast_atTop_iff (R := ℝ)).mp htop, ?_⟩
  have hz := tendsto_finsetSum Finset.univ fun i _ => (hw i).smul (tendsto_const_nhds (x := z i))
  simpa only [n, k, zero_add, smul_add, Finset.smul_sum, smul_smul, div_eq_inv_mul] using ha.add hz

/-- For any target in the closed convex hull of a set of outcomes, any
neighborhood and any lower date, some later finite word places the exact
prior-adjusted average in the interior of the neighborhood. -/
theorem exists_empirical_word (f : J → E) {y : E} (hy : y ∈ closure (convexHull ℝ (range f)))
    (χ : ℝ) (a : E) {U : Set E} (hU : U ∈ 𝓝 y) (N : ℕ) :
    ∃ n > N, ∃ word : Fin n → J, (χ + n)⁻¹ • (a + ∑ j, f (word j)) ∈ interior U := by
  obtain ⟨x, hx, hc⟩ := mem_closure_iff_nhds.mp hy _ (interior_mem_nhds.mpr hU)
  obtain ⟨ι, _, p, z, hp, hs, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hc
  choose letters hl using fun i => mem_range.mp (hz i)
  obtain ⟨htop, hlim⟩ := floor_totals hp hs z χ a
  rw [he] at hlim
  obtain ⟨r, hr, hm⟩ := ((htop.eventually (eventually_gt_atTop N)).and
    (hlim.eventually (isOpen_interior.eventually_mem hx))).exists
  obtain ⟨word, hw⟩ := word_of_counts f letters fun i => ⌊p i * r⌋₊
  refine ⟨_, hr, word, ?_⟩
  rw [hw]
  simpa only [hl] using hm

end CQL.Probability
