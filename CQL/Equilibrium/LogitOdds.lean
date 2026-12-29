module

public import CQL.Equilibrium.Elementary
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The common odds characterization of logit on a rich menu domain,
Appendix Lemma B.3, physical p. 60. Choice probabilities live on every real
valuation and every supported row; an unavailable class has probability zero. -/

@[expose] public section
noncomputable section

open Finset
namespace CQL.Odds

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- A common odds function, translation-invariant choice and weak own monotonicity.
The probabilities already have unit sum on each menu because they form a choice profile. -/
def Conditions (Q : Valuation S → ChoiceProfile H) : Prop :=
  (∀ (v : Valuation S) (ω : Menu H) (s : S), s ∈ ω.val → 0 < (Q v).val ω s) ∧
  Continuous Q ∧
  (∃ r : ℝ → ℝ → ℝ, ∀ (v : Valuation S) (ω : Menu H) (s t : S),
    s ∈ ω.val → t ∈ ω.val → s ≠ t → (Q v).val ω s / (Q v).val ω t = r (v s) (v t)) ∧
  (∀ (v : Valuation S) (c : ℝ), Q (fun s => v s + c) = Q v) ∧
  (∀ (v w : Valuation S) (ω : Menu H) (s : S), s ∈ ω.val →
    (∀ i, i ≠ s → v i = w i) → v s ≤ w s → (Q v).val ω s ≤ (Q w).val ω s)

/-- One actually strict own response suffices to rule out the uniform rule. -/
def StrictOwnIncrease (Q : Valuation S → ChoiceProfile H) : Prop :=
  ∃ (v w : Valuation S) (ω : Menu H) (s : S), s ∈ ω.val ∧
    (∀ i, i ≠ s → v i = w i) ∧ v s < w s ∧ (Q v).val ω s < (Q w).val ω s

private def share (b : ℝ) (v : Valuation S) (ω : Finset S) (s : S) : ℝ :=
  Real.exp (b * v s) / ∑ t ∈ ω, Real.exp (b * v t)

omit [Fintype S] in
private theorem share_erase (b : ℝ) (v : Valuation S) {ω : Finset S} {s : S} (hs : s ∈ ω) :
    share b v ω s = Real.exp (b * v s) / ((∑ t ∈ ω.erase s, Real.exp (b * v t)) + Real.exp (b * v s)) := by
  rw [share, sum_erase_add _ _ hs]

omit [Fintype S] in
private theorem erase_eq (b : ℝ) (v w : Valuation S) (ω : Finset S) (s : S)
    (h : ∀ i, i ≠ s → v i = w i) :
    ∑ t ∈ ω.erase s, Real.exp (b * v t) = ∑ t ∈ ω.erase s, Real.exp (b * w t) :=
  sum_congr rfl fun t ht => by rw [h t (mem_erase.mp ht).1]

omit [Fintype S] in
private theorem share_le (b : ℝ) (v w : Valuation S) {ω : Finset S} {s : S} (hs : s ∈ ω)
    (h : ∀ i, i ≠ s → v i = w i) (hown : b * v s ≤ b * w s) :
    share b v ω s ≤ share b w ω s := by
  rw [share_erase b v hs, share_erase b w hs, erase_eq b v w ω s h]
  let a := ∑ t ∈ ω.erase s, Real.exp (b * w t)
  have ha : 0 ≤ a := sum_nonneg fun _ _ => (Real.exp_pos _).le
  apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos ha (Real.exp_pos _)) (add_pos_of_nonneg_of_pos ha (Real.exp_pos _))).2
  change Real.exp (b*v s) * (a + Real.exp (b*w s)) ≤ Real.exp (b*w s) * (a + Real.exp (b*v s))
  linarith only [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hown) ha]

omit [Fintype S] in
private theorem share_lt (b : ℝ) (v w : Valuation S) {ω : Finset S} {s : S} (hs : s ∈ ω)
    (hr : ∃ t ∈ ω, t ≠ s) (h : ∀ i, i ≠ s → v i = w i) (hown : b * v s < b * w s) :
    share b v ω s < share b w ω s := by
  rw [share_erase b v hs, share_erase b w hs, erase_eq b v w ω s h]
  let a := ∑ t ∈ ω.erase s, Real.exp (b * w t)
  obtain ⟨t, ht, hts⟩ := hr
  have ha : 0 < a := sum_pos (fun _ _ => Real.exp_pos _) ⟨t, mem_erase.mpr ⟨hts,ht⟩⟩
  apply (div_lt_div_iff₀ (add_pos ha (Real.exp_pos _)) (add_pos ha (Real.exp_pos _))).2
  change Real.exp (b*v s) * (a + Real.exp (b*w s)) < Real.exp (b*w s) * (a + Real.exp (b*v s))
  linarith only [mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hown) ha]

private theorem logit_eq_share (β : Sensitivity) (v : Valuation S) (ω : Menu H) {s : S} (hs : s ∈ ω.val) :
    (logitProfile H β v).val ω s = share (β : ℝ) v ω.val s := logit_of_mem β v hs

/-- B.3.p2. Every nonnegative logit scale satisfies all original behavioral restrictions;
this direction permits a domain consisting entirely of small menus. -/
theorem logit_conditions (H : MenuSupport S) (β : Sensitivity) : Conditions (logitProfile H β) := by
  refine ⟨fun v ω s hs => (logit_pos_iff β v ω.val s).2 hs, ?_, ?_, logitProfile_add_const H β, ?_⟩
  · exact (continuous_logitProfile_joint H).comp (continuous_id.prodMk continuous_const)
  · refine ⟨fun a b => Real.exp ((β : ℝ) * (a-b)), fun v ω s t hs ht _ => ?_⟩
    change logit β v ω.val s / logit β v ω.val t = Real.exp ((β:ℝ) * (v s-v t))
    rw [logit_of_mem β v hs, logit_of_mem β v ht, mul_sub, Real.exp_sub]
    field_simp [(denom_pos β v ⟨s,hs⟩).ne', (Real.exp_pos ((β:ℝ)*v t)).ne']
  · intro v w ω s hs same hown
    rw [logit_eq_share β v ω hs, logit_eq_share β w ω hs]
    exact share_le _ v w hs same (mul_le_mul_of_nonneg_left hown β.2)

/-- Positive sensitivity gives strict increases at every nontrivial available row
when only the chosen score rises. -/
theorem logit_own_strict {β : Sensitivity} (hβ : 0 < β) (v w : Valuation S) (ω : Menu H)
    {s : S} (hs : s ∈ ω.val) (hr : ∃ t ∈ ω.val, t ≠ s)
    (same : ∀ i, i ≠ s → v i = w i) (hvs : v s < w s) :
    (logitProfile H β v).val ω s < (logitProfile H β w).val ω s := by
  rw [logit_eq_share β v ω hs, logit_eq_share β w ω hs]
  exact share_lt _ v w hs hr same (mul_lt_mul_of_pos_left hvs hβ)

private def assign (i j : S) (a b c : ℝ) : Valuation S := fun s =>
  if s = i then a else if s = j then b else c

private theorem exponential_odds (Q : Valuation S → ChoiceProfile H)
    (rich : ∃ ω : Menu H, 3 ≤ ω.val.card)
    (positive : ∀ (v : Valuation S) (ω : Menu H) (s : S), s ∈ ω.val → 0 < (Q v).val ω s)
    (continuous : Continuous Q) (r : ℝ → ℝ → ℝ)
    (odds : ∀ (v : Valuation S) (ω : Menu H) (s t : S), s ∈ ω.val → t ∈ ω.val → s ≠ t →
      (Q v).val ω s / (Q v).val ω t = r (v s) (v t))
    (shift : ∀ (v : Valuation S) (c : ℝ), Q (fun s => v s + c) = Q v) :
    ∃ b : ℝ, ∀ a c, r a c = Real.exp (b*a) / Real.exp (b*c) := by
  obtain ⟨ω,hcard⟩ := rich
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp hcard
  have cycle (a b c : ℝ) : r a c = r a b * r b c := by
    let v := assign i j a b c
    have ij := odds v ω i j hi hj hij
    have jk := odds v ω j k hj hk hjk
    have ik := odds v ω i k hi hk hik
    simp [v, assign, hij.symm, hik.symm, hjk.symm] at ij jk ik
    rw [← ik, ← ij, ← jk]
    exact (div_mul_div_cancel₀ (positive v ω j hj).ne').symm
  let w := fun a => r a 0
  let v := fun a => assign i j a 0 0
  have v0 (a : ℝ) : (Q (v a)).val ω i / (Q (v a)).val ω j = w a := by
    simpa [v, assign, w, hij.symm] using odds (v a) ω i j hi hj hij
  have wp (a : ℝ) : 0 < w a := (v0 a) ▸ div_pos (positive (v a) ω i hi) (positive (v a) ω j hj)
  have vc : Continuous v := by
    apply continuous_pi
    intro s
    by_cases h : s = i
    · simp [v, assign, h]; fun_prop
    · simp [v, assign, h]; fun_prop
  have wc : Continuous w := by
    rw [← funext v0]
    exact (((continuous_choiceProfile_entry ω i).comp continuous).comp vc).div
      (((continuous_choiceProfile_entry ω j).comp continuous).comp vc) (fun a => (positive (v a) ω j hj).ne')
  have translate (a c : ℝ) : r (a+c) c = r a 0 := by
    let vc' : Valuation S := fun s => v a s + c
    have hc := odds vc' ω i j hi hj hij
    have eq := congrArg (fun p : ChoiceProfile H => p.val ω i / p.val ω j) (shift (v a) c)
    calc
      r (a+c) c = (Q vc').val ω i / (Q vc').val ω j := by simpa [vc', v, assign, hij.symm] using hc.symm
      _ = (Q (v a)).val ω i / (Q (v a)).val ω j := eq
      _ = r a 0 := v0 a
  have wm (a c : ℝ) : w (a+c) = w a * w c := by
    simpa only [w, translate] using cycle (a+c) c 0
  have wzero : w 0 = 1 := by
    have hz : w 0 = w 0 * w 0 := by simpa using wm 0 0
    exact (mul_left_cancel₀ (wp 0).ne' (show w 0 * w 0 = w 0 * 1 by simpa using hz.symm))
  let L : ℝ →+ ℝ := {
    toFun := fun a => Real.log (w a)
    map_zero' := by simp [wzero]
    map_add' := fun a b => by rw [wm, Real.log_mul (wp a).ne' (wp b).ne'] }
  have lc : Continuous L := wc.log fun a => (wp a).ne'
  have wx (a : ℝ) : w a = Real.exp (L 1 * a) := by
    have linear : L a = L 1 * a := by simpa [smul_eq_mul, mul_comm] using map_real_smul L lc a (1:ℝ)
    rw [← linear]
    exact (Real.exp_log (wp a)).symm
  refine ⟨L 1, fun a c => ?_⟩
  rw [← wx, ← wx]
  apply (eq_div_iff (wp c).ne').2
  exact (cycle a c 0).symm

/-- Pairwise odds and row normalization recover each actual probability, including
singleton rows on which a comparison with another class is unavailable. -/
private theorem normalized (Q : Valuation S → ChoiceProfile H) (b : ℝ)
    (positive : ∀ (v : Valuation S) (ω : Menu H) (s : S), s ∈ ω.val → 0 < (Q v).val ω s)
    (ratio : ∀ (v : Valuation S) (ω : Menu H) (s t : S), s ∈ ω.val → t ∈ ω.val → s ≠ t →
      (Q v).val ω s / (Q v).val ω t = Real.exp (b * v s) / Real.exp (b * v t))
    (v : Valuation S) (ω : Menu H) (s : S) (hs : s ∈ ω.val) :
    (Q v).val ω s = share b v ω.val s := by
  let e := fun i => Real.exp (b*v i)
  have cross (t : S) (ht : t ∈ ω.val) : (Q v).val ω s * e t = (Q v).val ω t * e s := by
    by_cases hst : s = t
    · rw [hst]
    · calc
        _ = e s * (Q v).val ω t := (div_eq_div_iff (positive v ω t ht).ne' (Real.exp_pos (b*v t)).ne').mp (ratio v ω s t hs ht hst)
        _ = _ := mul_comm _ _
  apply (eq_div_iff (Finset.sum_pos (fun i _ => Real.exp_pos (b*v i)) ⟨s,hs⟩).ne').2
  change (Q v).val ω s * ∑ t ∈ ω.val, e t = e s
  rw [Finset.mul_sum, Finset.sum_congr rfl cross, ← Finset.sum_mul, (Q v).sum_row ω, one_mul]

/-- B.3.p1. One nonnegative sensitivity represents all scores and menus. -/
theorem exists_logit_of_conditions (rich : ∃ ω : Menu H, 3 ≤ ω.val.card)
    (Q : Valuation S → ChoiceProfile H) (hQ : Conditions Q) :
    ∃ β : Sensitivity, ∀ v, Q v = logitProfile H β v := by
  obtain ⟨positive, hc, ⟨r, hr⟩, hshift, hown⟩ := hQ
  obtain ⟨b,hb⟩ := exponential_odds Q rich positive hc r hr hshift
  have entries := normalized Q b positive (fun v ω s t hs ht hst => (hr v ω s t hs ht hst).trans (hb _ _))
  obtain ⟨ω,hcard⟩ := rich
  obtain ⟨s,t,_,hs,ht,_,hst,_,_⟩ := Finset.two_lt_card_iff.mp hcard
  let v : Valuation S := fun _ => 0
  let w : Valuation S := fun i => if i=s then 1 else 0
  have same (i : S) (his : i ≠ s) : v i = w i := by simp [v,w,his]
  have bpos : 0 ≤ b := by
    by_contra! hneg
    have h₁ := hown v w ω s hs same (by simp [v,w])
    rw [entries v ω s hs, entries w ω s hs] at h₁
    exact (not_lt_of_ge h₁) (share_lt b w v hs ⟨t,ht,hst.symm⟩ (fun i h => (same i h).symm) (by simpa [v,w] using hneg))
  let β : Sensitivity := ⟨b,bpos⟩
  refine ⟨β, fun v' => Subtype.ext (funext fun ν => funext fun i => ?_)⟩
  by_cases hi : i ∈ ν.val
  · exact (entries v' ν i hi).trans (logit_eq_share β v' ν hi).symm
  · exact ((Q v').of_notMem ν hi).trans (logit_of_notMem β v' hi).symm

/-- The strict variant uses the same scale on every row; a single observed strict own
increase eliminates zero sensitivity. -/
theorem exists_positive_logit (rich : ∃ ω : Menu H, 3 ≤ ω.val.card)
    (Q : Valuation S → ChoiceProfile H) (hQ : Conditions Q) (strict : StrictOwnIncrease Q) :
    ∃ β : Sensitivity, 0 < β ∧ ∀ v, Q v = logitProfile H β v := by
  obtain ⟨β, hβ⟩ := exists_logit_of_conditions rich Q hQ
  refine ⟨β, lt_of_le_of_ne (show (0:Sensitivity) ≤ β from β.2) ?_, hβ⟩
  rintro rfl
  obtain ⟨v,w,ω,s,_,_,_,hs⟩ := strict
  rw [hβ v, hβ w] at hs
  change logit 0 v ω.val s < logit 0 w ω.val s at hs
  simp only [logit_zero, lt_self_iff_false] at hs

end CQL.Odds
