module

public import CQL.Examples.RobustUniqueOdds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Limiting share equations at the positive perturbation

December 24, E.2, proof steps 1 and 2. Parameters and sensitivities vary
together. The exact odds formula treats (1,1) before taking a quotient.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace CQL.Cycling.Robust

section Coordinates

variable {α : Type*} {l : Filter α} {θ : α → Θ} {q r : α → ℝ} {x y : ℝ}

/-- The eight coordinate limits in the full relative topology at θ₊. -/
theorem tendsto_plus_coordinates (hθ : Tendsto θ l (𝓝 plus)) :
    Tendsto (fun n => (θ n).a) l (𝓝 (1/3)) ∧
    Tendsto (fun n => (θ n).b) l (𝓝 (1/3)) ∧
    Tendsto (fun n => (θ n).c) l (𝓝 (1/3)) ∧
    Tendsto (fun n => (θ n).u) l (𝓝 (1/100)) ∧
    Tendsto (fun n => (θ n).v) l (𝓝 1) ∧
    Tendsto (fun n => (θ n).w) l (𝓝 (-1)) ∧
    Tendsto (fun n => (θ n).z) l (𝓝 (3/2)) ∧
    Tendsto (fun n => (θ n).t) l (𝓝 (-3/4)) := by
  have hm := tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hθ.fst_nhds)
  have hp := tendsto_pi_nhds.mp hθ.snd_nhds
  refine ⟨hm rowAB, hm rowBC, hm rowC, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : plus.u = 1 / 100 := by simp [Θ.u, plus, rowAB]
    rw [← hu]
    exact hp ⟨rowAB, 0, by decide⟩
  · have hv : plus.v = 1 := by simp [Θ.v, plus, rowAB]
    rw [← hv]
    exact hp ⟨rowAB, 1, by decide⟩
  · have hw : plus.w = -1 := by simp [Θ.w, plus, rowBC, show bc ≠ ab by decide]
    rw [← hw]
    exact hp ⟨rowBC, 1, by decide⟩
  · have hz : plus.z = 3/2 := by
      simp [Θ.z, plus, rowBC, show bc ≠ ab by decide, show (2 : Classes) ≠ 1 by decide]
    rw [← hz]
    exact hp ⟨rowBC, 2, by decide⟩
  · have ht : plus.t = -3/4 := by
      simp [Θ.t, plus, rowC, show onlyC ≠ ab by decide, show onlyC ≠ bc by decide]
    rw [← ht]
    exact hp ⟨rowC, 2, by decide⟩

/-- B's continuous limit away from the zero-frequency corner. -/
theorem tendsto_B_plus (hθ : Tendsto θ l (𝓝 plus))
    (hq : Tendsto q l (𝓝 x)) (hr : Tendsto r l (𝓝 y)) (hd : 0 < 2 - x - y) :
    Tendsto (fun n => (θ n).B (q n) (r n)) l (𝓝 ((y-x) / (2-x-y))) := by
  obtain ⟨ha, hb, _, _, hv, hw, _, _⟩ := tendsto_plus_coordinates hθ
  have hX := ha.mul (hq.const_sub 1)
  have hY := hb.mul (hr.const_sub 1)
  have hd' : 0 < (1/3) * (1-x) + (1/3) * (1-y) := by linarith
  have he : (y-x) / (2-x-y) =
      (1 * ((1/3) * (1-x)) + -1 * ((1/3) * (1-y))) /
        ((1/3) * (1-x) + (1/3) * (1-y)) := by
    rw [div_eq_div_iff hd.ne' hd'.ne']
    ring
  rw [he]
  exact ((hv.mul hX).add (hw.mul hY)).div (hX.add hY) hd'.ne'

/-- C has a continuous extension to the entire closed interval. -/
theorem tendsto_C_plus (hθ : Tendsto θ l (𝓝 plus))
    (hr : Tendsto r l (𝓝 y)) (hy : 0 ≤ y) :
    Tendsto (fun n => (θ n).C (r n)) l (𝓝 ((3/2) * (y-1/2) / (1+y))) := by
  obtain ⟨_, hb, hc, _, _, _, hz, ht⟩ := tendsto_plus_coordinates hθ
  have hd : 0 < 1 + y := by linarith
  have hd' : 0 < 1/3 + (1/3) * y := by linarith
  have he : (3/2) * (y-1/2) / (1+y) =
      (1/3 * (-3/4) + (1/3) * (3/2) * y) / (1/3 + (1/3) * y) := by
    rw [div_eq_div_iff hd.ne' hd'.ne']
    ring
  rw [he]
  exact ((hc.mul ht).add ((hb.mul hz).mul hr)).div (hc.add (hb.mul hr)) hd'.ne'

end Coordinates

/-- A limiting probability below one rules out a strictly positive limiting gap.
A limiting probability above zero rules out a strictly negative limiting gap. -/
private theorem limit_gap {β : ℕ → Sensitivity} {f p : ℕ → ℝ} {d x : ℝ}
    (hβ : Tendsto β atTop atTop) (hf : Tendsto f atTop (𝓝 d)) (hp : Tendsto p atTop (𝓝 x))
    (he : ∀ n, Real.sigmoid (β n * f n) = p n) :
    (x < 1 → d ≤ 0) ∧ (0 < x → 0 ≤ d) := by
  have hb := NNReal.tendsto_coe_atTop.mpr hβ
  constructor
  · intro hx
    by_contra! h
    exact hx.ne' (tendsto_nhds_unique_of_forall
      (Real.tendsto_sigmoid_atTop.comp (hb.atTop_mul_pos h hf)) hp he)
  · intro hx
    by_contra! h
    exact hx.ne (tendsto_nhds_unique_of_forall
      (Real.tendsto_sigmoid_atBot.comp (hb.atTop_mul_neg h hf)) hp he)

/-- At the positive perturbation the limiting inequalities force both
probabilities into the interior and hence pin both of them. -/
private theorem mixed_of_balances {q r B C : ℝ} (hq : q ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hB : B * (2-q-r) = r-q) (hC : C * (1+r) = (3/2) * (r-1/2))
    (ha : (q < 1 → 1/100 - B ≤ 0) ∧ (0 < q → 0 ≤ 1/100 - B))
    (hc : (r < 1 → C - B ≤ 0) ∧ (0 < r → 0 ≤ C - B))
    (hcorner : q = 1 → r = 1 → B = 1) :
    (q, r) = ((7378/14751 : ℝ), (76/149 : ℝ)) := by
  have hq1 : q < 1 := by
    rcases hq.2.eq_or_lt with h | h
    · subst q
      have ha' := ha.2 (by norm_num)
      rcases hr.2.eq_or_lt with h | h
      · linarith [hcorner rfl h]
      have hB' : B = -1 := by
        apply mul_right_cancel₀ (sub_pos.mpr h).ne'
        linarith
      have hle : C ≤ -1 := by linarith [hc.1 h]
      linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ 1+r by linarith [hr.1]), hr.1]
    exact h
  have hr1 : r < 1 := by
    rcases hr.2.eq_or_lt with h | h
    · subst r
      have hB' : B = 1 := by
        apply mul_right_cancel₀ (sub_pos.mpr hq1).ne'
        linarith
      linarith [hc.2 (by norm_num)]
    exact h
  have hr0 : 0 < r := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      have hB' : 0 < B := by linarith [ha.1 hq1]
      linarith [mul_pos hB' (show 0 < 2-q by linarith), hq.1]
    exact h
  have hq0 : 0 < q := by
    rcases hq.1.eq_or_lt with h | h
    · subst q
      have hle : B * (2-0-r) * (1+r) ≤ C * (1+r) * (2-0-r) := by
        rw [mul_assoc, mul_assoc C, mul_comm (1+r)]
        exact mul_le_mul_of_nonneg_right (by linarith [hc.2 hr0])
          (mul_nonneg (by linarith) (by linarith))
      rw [hB, hC] at hle
      linarith only [hle, sq_nonneg (20*r-11)]
    exact h
  have hBeq : B = 1/100 := by linarith [ha.1 hq1, ha.2 hq0]
  have hCeq : C = 1/100 := by linarith [hc.1 hr1, hc.2 hr0]
  rw [hBeq] at hB
  rw [hCeq] at hC
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

section Limits

variable {θ : ℕ → Θ} {β : ℕ → Sensitivity} {p : ℕ → ℝ × ℝ} {q r : ℝ}

/-- The regular formula suffices unless both shares approach one. At that
corner the odds formula makes the limiting value of B equal to v. -/
private theorem exists_limit_B (hθ : Tendsto θ atTop (𝓝 plus))
    (hβ : Tendsto β atTop atTop) (hp : Tendsto p atTop (𝓝 (q,r)))
    (hq : q ∈ Icc 0 1) (hr : r ∈ Icc 0 1) (he : ∀ n, (θ n).field (β n) (p n) = 0) :
    ∃ B, Tendsto (fun n => (θ n).B (p n).1 (p n).2) atTop (𝓝 B) ∧
      B * (2-q-r) = r-q ∧ (q = 1 → r = 1 → B = 1) := by
  by_cases h : q = 1 ∧ r = 1
  · rcases h with ⟨rfl, rfl⟩
    refine ⟨1, ?_, by norm_num, fun _ _ => rfl⟩
    obtain ⟨ha, hb, _, hu, hv, hw, _, _⟩ := tendsto_plus_coordinates hθ
    have hC := tendsto_C_plus hθ hp.snd_nhds hr.1
    have hneg := (NNReal.tendsto_coe_atTop.mpr hβ).atTop_mul_neg
      (show 1/100 - (3/2) * (1-1/2) / (1+1) < (0 : ℝ) by norm_num) (hu.sub hC)
    have hX := ha.mul hp.fst_nhds
    have hY := (hb.mul hp.snd_nhds).mul (Real.tendsto_exp_atBot.comp hneg)
    have hlim := ((hv.mul hX).add (hw.mul hY)).div (hX.add hY) (by norm_num)
    norm_num at hlim
    exact hlim.congr fun n => ((θ n).B_eq_odds (he n)).symm
  have hd : 0 < 2-q-r := by
    by_contra! hle
    exact h ⟨by linarith [hq.2, hr.2], by linarith [hq.2, hr.2]⟩
  exact ⟨_, tendsto_B_plus hθ hp.fst_nhds hp.snd_nhds hd, div_mul_cancel₀ _ hd.ne',
    fun hq hr => (h ⟨hq, hr⟩).elim⟩

/-- Every convergent sequence of equilibrium shares with θ tending to θ₊
and sensitivity diverging must converge to the pair from (E.22). -/
theorem limit_shares_eq (hθ : Tendsto θ atTop (𝓝 plus))
    (hβ : Tendsto β atTop atTop) (hp : Tendsto p atTop (𝓝 (q,r)))
    (he : ∀ n, (θ n).field (β n) (p n) = 0) :
    (q,r) = ((7378/14751 : ℝ), (76/149 : ℝ)) := by
  have hm (n : ℕ) := (θ n).mem_of_field_zero (he n)
  have hq : q ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto hp.fst_nhds
    (Eventually.of_forall fun n => Ioo_subset_Icc_self (hm n).1)
  have hr : r ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto hp.snd_nhds
    (Eventually.of_forall fun n => Ioo_subset_Icc_self (hm n).2)
  obtain ⟨B,hB,hbal,hcorner⟩ := exists_limit_B hθ hβ hp hq hr he
  have hu := (tendsto_plus_coordinates hθ).2.2.2.1
  have hC := tendsto_C_plus hθ hp.snd_nhds hr.1
  have ha := limit_gap hβ (hu.sub hB) hp.fst_nhds (fun n => ((θ n).share_eq (he n)).1)
  have hc := limit_gap hβ (hC.sub hB) hp.snd_nhds (fun n => ((θ n).share_eq (he n)).2)
  exact mixed_of_balances hq hr hbal
    (div_mul_cancel₀ _ (show (1+r) ≠ 0 by linarith [hr.1])) ha hc hcorner

end Limits

/-- Uniform localization at (E.22). The requested neighborhood may restrict
the parameters and the equilibrium shares jointly. The threshold is chosen
before either the parameter or the equilibrium. -/
theorem uniform_localization {W : Set (Θ × ℝ × ℝ)}
    (hW : W ∈ 𝓝 (plus, (7378/14751 : ℝ), (76/149 : ℝ))) :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        ∀ p : ℝ × ℝ, θ.field β p = 0 → (θ,p) ∈ W := by
  have htail : ∀ᶠ z in 𝓝 plus ×ˢ (atTop : Filter Sensitivity),
      ∀ p : ℝ × ℝ, z.1.field z.2 p = 0 → (z.1,p) ∈ W := by
    by_contra h
    obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
    push Not at hbad
    choose p he hout using hbad
    have hm (n : ℕ) : p n ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      have hh := (s n).1.mem_of_field_zero (he n)
      exact ⟨Ioo_subset_Icc_self hh.1, Ioo_subset_Icc_self hh.2⟩
    obtain ⟨⟨q,r⟩, _, φ, hφ, hp⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hm
    have hθ := hs.fst.comp hφ.tendsto_atTop
    have hβ := hs.snd.comp hφ.tendsto_atTop
    have heq := limit_shares_eq hθ hβ hp (fun n => he (φ n))
    rw [heq] at hp
    obtain ⟨n, hn⟩ := ((hθ.prodMk_nhds hp).eventually hW).exists
    exact hout (φ n) hn
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.mp htail
  obtain ⟨U, hU, hopen, hplus⟩ := mem_nhds_iff.mp (show {θ | pa θ} ∈ 𝓝 plus from hpa)
  obtain ⟨b, hb⟩ := eventually_atTop.mp hpb
  exact ⟨U, hopen, hplus, max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun θ hθ β hβ => h (hU hθ) (hb β ((le_max_left _ _).trans hβ))⟩

end CQL.Cycling.Robust
