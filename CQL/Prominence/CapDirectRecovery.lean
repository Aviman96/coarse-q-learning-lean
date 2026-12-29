module

public import CQL.Prominence.CapPrograms

/-! G.9 direct sales and strict approximations at the same cap, pp. 115–116. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem capped_direct_implementation (M : Market J) (ρ : Fraction) (d : Fin J → ℝ)
    (hd : d ∈ cappedDirect M ρ) (hs : 0 < surplus M M.outside d) :
    ∃ p : Rule J, frequency p ≤ (ρ:ℝ) ∧ ruleVector p = d ∧ limitSales M p = d := by
  let p : Rule J := fun i => ⟨d i,hd.1 i⟩
  have cap : frequency p ≤ (ρ:ℝ) := (direct_frequency_iff M ρ d).mpr hd.2.1
  have zero : 0 < frequency p := by
    apply lt_of_le_of_ne (frequency_nonneg p)
    intro hz
    have he : d = 0 := funext ((frequency_eq_zero_iff M p).mp hz.symm)
    simp [he] at hs
  have one : frequency p < 1 := by
    apply lt_of_le_of_ne (frequency_le_one M p)
    intro hz
    have he : d = 1 := funext ((frequency_eq_one_iff M p).mp hz)
    rw [he,surplus_one] at hs
    exact (mul_neg_of_pos_of_neg M.card_pos (sub_neg.mpr M.mean_lt_outside)).not_gt hs
  have exactSur (a : ℝ) : surplus M a d = ((J:ℝ)*frequency p)*(promotedMean M p-a) := by
    change surplus M a (ruleVector p) = _
    rw [surplus_rule,surplusMoment_eq_frequency M a p zero,mul_assoc]
  have both := mul_pos M.card_pos zero
  have low : M.outside < promotedMean M p := sub_pos.mp (pos_of_mul_pos_right ((exactSur _).symm ▸ hs) both.le)
  have high : promotedMean M p ≤ M.competitor := by
    have hc := hd.2.2.2
    rw [exactSur] at hc
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hc both)
  refine ⟨p,cap,rfl,funext fun i => ?_⟩
  simp [limitSales,limitRates,zero.ne',one.ne,low.not_gt,low.ne',high,sales,p]

private theorem surplus_shift (M : Market J) (a b : ℝ) (d : Fin J → ℝ) :
    surplus M a d = surplus M b d+(b-a)*∑ i, d i := by
  simp only [surplus,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A positive-cap feasible seed with strict inequalities on both payoff moments. -/
theorem capped_direct_seed (M : Market J) (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) :
    ∃ r ∈ cappedDirect M ρ, 0 < surplus M M.outside r ∧ surplus M M.competitor r < 0 := by
  obtain ⟨h,hh⟩ := M.some_above_outside
  let t := (M.outside + min M.competitor (M.product h))/2
  have above := lt_min M.outside_lt_competitor hh
  have tO : M.outside < t := by dsimp [t]; linarith
  have tC : t < M.competitor := by dsimp [t]; linarith [min_le_left M.competitor (M.product h)]
  have th : t < M.product h := by dsimp [t]; linarith [min_le_right M.competitor (M.product h)]
  let b := M.product h-t
  let a := (J:ℝ)*(t-mean M.product)
  have hb : 0 < b := sub_pos.mpr th
  have ha : 0 < a := mul_pos M.card_pos (sub_pos.mpr (M.mean_lt_outside.trans tO))
  let e (i : Fin J) : ℝ := if i=h then 1 else 0
  let w (i : Fin J) := b+a*e i
  have we (i : Fin J) : e i ∈ Icc 0 1 := by unfold e; split <;> norm_num
  have wp (i : Fin J) : 0 < w i := add_pos_of_pos_of_nonneg hb (mul_nonneg ha.le (we i).1)
  have wb (i : Fin J) : w i ≤ b+a := by simpa [w] using add_le_add_right (mul_le_mul_of_nonneg_left (we i).2 ha.le) b
  have calibrated : surplus M t w = 0 := by
    have unit : surplus M t e = M.product h-t := by simp [surplus,e,mul_ite]
    rw [show w = (fun i => b+a*e i) from rfl,surplus_add_const,surplus_one,unit]
    dsimp [b,a]
    ring
  let scale := (ρ:ℝ)/(b+a)
  have den := add_pos hb ha
  have hs : 0 < scale := div_pos hρ den
  let r (i : Fin J) := scale*w i
  have rp (i : Fin J) : 0 < r i := mul_pos hs (wp i)
  have rc (i : Fin J) : r i ≤ (ρ:ℝ) := (mul_le_mul_of_nonneg_left (wb i) hs.le).trans_eq (div_mul_cancel₀ _ den.ne')
  have rt : surplus M t r = 0 := by
    calc
      _ = scale*surplus M t w := by
        simp only [surplus,r,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [calibrated,mul_zero]
  have total : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => rp i) ⟨h,Finset.mem_univ _⟩
  have lo : 0 < surplus M M.outside r := by rw [surplus_shift M _ t,rt,zero_add]; exact mul_pos (sub_pos.mpr tO) total
  have hi : surplus M M.competitor r < 0 := by rw [surplus_shift M _ t,rt,zero_add]; exact mul_neg_of_neg_of_pos (sub_neg.mpr tC) total
  refine ⟨r,⟨fun i => ⟨(rp i).le,(rc i).trans ρ.2.2⟩,?_,lo.le,hi.le⟩,lo,hi⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => rc i)

/-- The actual policies and their strictly outside-feasible direct allocations stay under the original cap at every term. -/
theorem capped_direct_approximation (M : Market J) (ρ : Fraction) (hρ : 0 < (ρ:ℝ))
    (d : Fin J → ℝ) (hd : d ∈ cappedDirect M ρ) :
    ∃ p : ℕ → Rule J, (∀ n, frequency (p n) ≤ (ρ:ℝ) ∧ ruleVector (p n) ∈ cappedDirect M ρ ∧
      0 < surplus M M.outside (ruleVector (p n)) ∧ limitSales M (p n) = ruleVector (p n)) ∧
      Tendsto (limitSales M ∘ p) atTop (𝓝 d) := by
  obtain ⟨r,hr,strict,_⟩ := capped_direct_seed M ρ hρ
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he (n : ℕ) : ε n ∈ Ioc 0 1 := by
    refine ⟨by dsimp [ε]; positivity,(div_le_one (by positivity : 0 < (n:ℝ)+1)).2 ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let x (n : ℕ) (i : Fin J) := (1-ε n)*d i+ε n*r i
  have combine (n : ℕ) : ∀ a b t : ℝ, a ≤ t → b ≤ t → (1-ε n)*a+ε n*b ≤ t := by
    intro a b t ha hb
    simpa only [sub_mul,one_mul,sub_add_cancel] using
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (he n).2)) (mul_le_mul_of_nonneg_left hb (he n).1.le)
  have sur (c : ℝ) (n : ℕ) : surplus M c (x n) = (1-ε n)*surplus M c d+ε n*surplus M c r := by
    simp only [surplus,x,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have pos (n : ℕ) : 0 < surplus M M.outside (x n) := by
    rw [sur]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (he n).2) hd.2.2.1) (mul_pos (he n).1 strict)
  have inSet (n : ℕ) : x n ∈ cappedDirect M ρ := by
    refine ⟨fun i => ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (he n).2) (hd.1 i).1)
      (mul_nonneg (he n).1.le (hr.1 i).1),combine n _ _ _ (hd.1 i).2 (hr.1 i).2⟩,?_,(pos n).le,?_⟩
    · simpa only [x,Finset.sum_add_distrib,← Finset.mul_sum] using combine n _ _ _ hd.2.1 hr.2.1
    · rw [sur]; exact combine n _ _ 0 hd.2.2.2 hr.2.2.2
  choose p cap eq sale using fun n => capped_direct_implementation M ρ (x n) (inSet n) (pos n)
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have xs : Tendsto x atTop (𝓝 d) := tendsto_pi_nhds.mpr fun i => by
    simpa [x] using (((tendsto_const_nhds (x := (1:ℝ))).sub he0).mul_const (d i)).add (he0.mul_const (r i))
  exact ⟨p,fun n => ⟨cap n,eq n ▸ inSet n,eq n ▸ pos n,(sale n).trans (eq n).symm⟩,xs.congr fun n => (sale n).symm⟩

end CQL.Prominence
