module

public import CQL.Prominence.RandomImplementation
public import CQL.Prominence.RandomFine

/-! December G.7. A single policy sequence, independent of population
weights. The supremum is taken over all common stationary rules. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def mixedProfit (M : Market J) (s : Fraction) : Rule J → ℝ :=
  populationProfit M (equilibriumBranch M) s none

def mixedValue (M : Market J) (s : Fraction) : ℝ :=
  (s:ℝ) * randomValue M + (1-(s:ℝ)) * fineValue M

theorem mixedProfit_eq (M : Market J) (s : Fraction) (p : Rule J) :
    mixedProfit M s p = (s:ℝ) * randomProfit M p + (1-(s:ℝ)) * fineProfit M p := rfl

@[simp] theorem mixedProfit_zero (M : Market J) : mixedProfit M 0 = fineProfit M := by
  funext p
  simp [mixedProfit_eq]

@[simp] theorem mixedProfit_one (M : Market J) : mixedProfit M 1 = randomProfit M := by
  funext p
  simp [mixedProfit_eq]

theorem mixedProfit_limit (M : Market J) (s : Fraction) (p : Rule J) :
    Tendsto (fun β => populationProfit M (equilibriumBranch M) s (some β) p)
      atTop (𝓝 (mixedProfit M s p)) :=
  FineLimits.population_limit M p s

theorem mixed_gap (M : Market J) (s : Fraction) (p : Rule J) :
    mixedValue M s - mixedProfit M s p =
      (s:ℝ) * (randomValue M - randomProfit M p) + (1-(s:ℝ)) * (fineValue M - fineProfit M p) := by
  rw [mixedValue,mixedProfit_eq]
  ring

/-- The upper bound even permits different rules for the two types. -/
theorem personalized_upper (M : Market J) (s : Fraction) (p q : Rule J) :
    (s:ℝ) * randomProfit M p + (1-(s:ℝ)) * fineProfit M q ≤ mixedValue M s :=
  add_le_add (mul_le_mul_of_nonneg_left ((random_value_lub M).1 ⟨p,rfl⟩) s.2.1)
    (mul_le_mul_of_nonneg_left (fineProfit_le M q) (sub_nonneg.mpr s.2.2))

theorem mixedProfit_le (M : Market J) (s : Fraction) (p : Rule J) :
    mixedProfit M s p ≤ mixedValue M s := personalized_upper M s p p

theorem mixed_replacement (M : Market J) (s : Fraction) (p : Rule J) :
    ∃ r : Rule J, fractionalCount r ≤ 1 ∧ mixedProfit M s p ≤ mixedProfit M s r ∧
      (mixedProfit M s p = mixedProfit M s r → frequency r ≤ frequency p) :=
  one_state_improvement (equilibriumBranch_isBranch M) s none p

theorem mixed_nonattainment (M : Market J) (s : Fraction) (hs : 0 < (s:ℝ))
    (hm : ∀ i, 0 < M.margin i) (p : Rule J) : mixedProfit M s p < mixedValue M s :=
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (random_nonattainment M hm p) hs)
    (mul_le_mul_of_nonneg_left (fineProfit_le M p) (sub_nonneg.mpr s.2.2))

theorem mixed_all_fine (M : Market J) :
    mixedProfit M 0 (fineSelector M) = mixedValue M 0 ∧
    ∀ p : Rule J, selectedMax (mixedProfit M 0) none p ↔ p = fineSelector M := by
  rw [mixedProfit_zero]
  exact ⟨by simpa [mixedValue] using fineSelector_optimal M,fine_selected_iff M⟩

theorem mixed_common_sequence (M : Market J) :
    ∃ (d : Rule J) (j : Fin J) (ε : ℕ → ℝ), GreedySales M d j ∧
      Tendsto ε atTop (𝓝[>] (0:ℝ)) ∧
      (∀ n, ε n ∈ Ioo 0 (d j : ℝ) ∧ fractionalCount (lowerAt d j (ε n)) ≤ 1 ∧
        promotedOnly M (lowerAt d j (ε n)) ∧ fineProfit M (lowerAt d j (ε n)) = fineValue M) ∧
      ∀ s : Fraction, Tendsto (fun n => mixedProfit M s (lowerAt d j (ε n))) atTop (𝓝 (mixedValue M s)) := by
  obtain ⟨d,j,ε,h,he,steps,_,hp⟩ := random_implementing_sequence M
  have hf (n) := fineProfit_of_full M _ (steps n).2.2.2
  refine ⟨d,j,ε,h,he,fun n => ⟨(steps n).1,(steps n).2.1,(steps n).2.2.1,hf n⟩,fun s => ?_⟩
  apply ((hp.const_mul (s:ℝ)).add_const ((1-(s:ℝ))*fineValue M)).congr
  intro n
  simp only [mixedProfit_eq,hf]

theorem mixed_value_lub (M : Market J) (s : Fraction) :
    IsLUB (range (mixedProfit M s)) (mixedValue M s) := by
  obtain ⟨d,j,ε,_,_,_,hp⟩ := mixed_common_sequence M
  exact ⟨by rintro _ ⟨p,rfl⟩; exact mixedProfit_le M s p,
    fun _ hub => le_of_tendsto (hp s) (.of_forall fun n => hub ⟨lowerAt d j (ε n),rfl⟩)⟩

theorem mixed_supremum (M : Market J) (s : Fraction) :
    sSup (range (mixedProfit M s)) = (s:ℝ) * randomValue M + (1-(s:ℝ)) * fineValue M :=
  (mixed_value_lub M s).csSup_eq (range_nonempty _)

private theorem component_converges {p q : ℕ → ℝ} {a b w : ℝ} (hw : 0 < w)
    (ha : ∀ n, p n ≤ a) (hq : Tendsto q atTop (𝓝 b))
    (bound : ∀ n, w * (a - p n) ≤ b - q n) : Tendsto p atTop (𝓝 a) := by
  have hg : Tendsto (fun n => a - p n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (ha n))
      (fun n => (le_div_iff₀ hw).2 ((mul_comm _ _).le.trans (bound n))) ?_
    simpa using (hq.const_sub b).div_const w
  simpa using hg.const_sub a

theorem coarse_of_mixed (M : Market J) (s : Fraction) (hs : 0 < (s:ℝ)) (p : ℕ → Rule J)
    (hp : Tendsto (mixedProfit M s ∘ p) atTop (𝓝 (mixedValue M s))) :
    Tendsto (randomProfit M ∘ p) atTop (𝓝 (randomValue M)) := by
  refine component_converges hs (fun n => (random_value_lub M).1 ⟨p n,rfl⟩) hp fun n => ?_
  rw [Function.comp_apply,Function.comp_apply,mixed_gap]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr (fineProfit_le M _)))

theorem fine_of_mixed (M : Market J) (s : Fraction) (hs : (s:ℝ) < 1) (p : ℕ → Rule J)
    (hp : Tendsto (mixedProfit M s ∘ p) atTop (𝓝 (mixedValue M s))) :
    Tendsto (fineProfit M ∘ p) atTop (𝓝 (fineValue M)) := by
  refine component_converges (sub_pos.mpr hs) (fun n => fineProfit_le M (p n)) hp fun n => ?_
  rw [Function.comp_apply,Function.comp_apply,mixed_gap]
  exact le_add_of_nonneg_left (mul_nonneg s.2.1 (sub_nonneg.mpr ((random_value_lub M).1 ⟨p n,rfl⟩)))

end CQL.Prominence
