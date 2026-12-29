module

public import CQL.Prominence.RandomSales

/-! December G.5, (G.17). Construct the allocation in decreasing
margin-to-shortfall order and certify it by the cutoff ratio. -/
@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence
variable {J : ℕ}

/-- Greedy filling with a strictly positive budget. The last included
state may itself be full. Ties need no specified order. -/
private theorem fillByRatio (w r : Fin J → ℝ) (s : Finset (Fin J))
    (hw : ∀ i ∈ s, 0 < w i) (S : ℝ) (pos : 0 < S) (fits : S ≤ ∑ i ∈ s, w i) :
    ∃ (j : Fin J) (x : Rule J), j ∈ s ∧ 0 < (x j : ℝ) ∧
      (∑ i ∈ s, w i * (x i : ℝ)) = S ∧
      ∀ i ∈ s, (i ≠ j → (x i : ℝ) = 0 ∨ (x i : ℝ) = 1) ∧
        (r j < r i → (x i : ℝ) = 1) ∧ (r i < r j → (x i : ℝ) = 0) := by
  induction s using Finset.strongInductionOn generalizing S with
  | _ s ih =>
    have ns : s.Nonempty := by
      by_contra! h
      rw [h, Finset.sum_empty] at fits
      exact pos.not_ge fits
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image s r ns
    by_cases stop : S ≤ w k
    · let f : Fraction := ⟨S / w k, (div_pos pos (hw k hk)).le, (div_le_one (hw k hk)).2 stop⟩
      let x : Rule J := fun i => if i = k then f else 0
      have ex : (x k : ℝ) = S / w k := by simp [x,f]
      have ez (i) (hi : i ≠ k) : (x i : ℝ) = 0 := by simp [x,hi]
      refine ⟨k,x,hk,ex.symm ▸ div_pos pos (hw k hk),?_,fun i hi =>
        ⟨fun h => .inl (ez i h),fun h => ((hmax i hi).not_gt h).elim,fun h => ez i (ne_of_apply_ne r h.ne)⟩⟩
      rw [Finset.sum_eq_single_of_mem k hk (fun i _ h => by rw [ez i h,mul_zero]),ex,
        mul_div_cancel₀ _ (hw k hk).ne']
    · have hrest : S - w k ≤ ∑ i ∈ s.erase k, w i :=
        (sub_le_iff_le_add).2 (fits.trans_eq (s.sum_erase_add w hk).symm)
      obtain ⟨j,y,hj,hpos,hy,hr⟩ := ih (s.erase k) (Finset.erase_ssubset hk)
        (fun i hi => hw i (Finset.mem_of_mem_erase hi)) _ (sub_pos.mpr (lt_of_not_ge stop)) hrest
      let x : Rule J := fun i => if i = k then 1 else y i
      have ex : (x k : ℝ) = 1 := by simp [x]
      have ey (i) (hi : i ≠ k) : x i = y i := ite_eq_right hi
      refine ⟨j,x,Finset.mem_of_mem_erase hj,by rw [ey j (Finset.ne_of_mem_erase hj)]; exact hpos,
        ?_,fun i hi => ?_⟩
      · rw [← s.sum_erase_add _ hk,ex,mul_one]
        rw [Finset.sum_congr rfl (g := fun i => w i * (y i : ℝ))
          (fun i hi => by rw [ey i (Finset.ne_of_mem_erase hi)]),hy,sub_add_cancel]
      · by_cases eq : i = k
        · subst i
          exact ⟨fun _ => .inr ex,fun _ => ex,fun h => ((hmax j (Finset.mem_of_mem_erase hj)).not_gt h).elim⟩
        rw [ey i eq]
        exact hr i (Finset.mem_erase.mpr ⟨eq,hi⟩)

def deficitStates (M : Market J) := Finset.univ.filter fun i => M.product i < M.outside
def shortfall (M : Market J) (i : Fin J) := M.outside - M.product i
def marginRatio (M : Market J) (i : Fin J) := M.margin i / shortfall M i

/-- All above-or-equal products are included. Among lower products,
the last included index supplies the common cutoff. -/
structure GreedySales (M : Market J) (d : Rule J) (j : Fin J) : Prop where
  deficit : M.product j < M.outside
  present : 0 < (d j : ℝ)
  binding : surplus M M.outside (ruleVector d) = 0
  full : ∀ i, M.outside ≤ M.product i → (d i : ℝ) = 1
  binary : ∀ i, i ≠ j → (d i : ℝ) = 0 ∨ (d i : ℝ) = 1
  higher : ∀ i, M.product i < M.outside → marginRatio M j < marginRatio M i → (d i : ℝ) = 1
  lower : ∀ i, M.product i < M.outside → marginRatio M i < marginRatio M j → (d i : ℝ) = 0

def favorableSurplus (M : Market J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ¬ M.product i < M.outside), (M.product i - M.outside)

theorem favorableSurplus_pos (M : Market J) : 0 < favorableSurplus M := by
  obtain ⟨j,hj⟩ := M.some_above_outside
  exact Finset.sum_pos' (fun i hi => sub_nonneg.mpr (le_of_not_gt (Finset.mem_filter.mp hi).2))
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.not_gt⟩,sub_pos.mpr hj⟩

theorem surplus_knapsack (M : Market J) (x : Fin J → ℝ)
    (h : ∀ i, M.outside ≤ M.product i → x i = 1) :
    surplus M M.outside x = favorableSurplus M - ∑ i ∈ deficitStates M, shortfall M i * x i := by
  rw [surplus, ← Finset.sum_filter_add_sum_filter_not _ (fun i => M.product i < M.outside),
    sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by unfold shortfall; ring
  · exact Finset.sum_congr rfl fun i hi => by rw [h i (le_of_not_gt (Finset.mem_filter.mp hi).2),mul_one]

theorem greedySales_exists (M : Market J) : ∃ (d : Rule J) (j : Fin J), GreedySales M d j := by
  have fits : favorableSurplus M < ∑ i ∈ deficitStates M, shortfall M i := by
    have h := negative_all_sales M
    rw [surplus_knapsack M 1 (fun _ _ => rfl)] at h
    simpa using sub_neg.mp h
  have mem (i : Fin J) : i ∈ deficitStates M ↔ M.product i < M.outside := by simp [deficitStates]
  obtain ⟨j,x,hj,hpos,budget,order⟩ := fillByRatio (shortfall M) (marginRatio M) (deficitStates M)
    (fun i hi => sub_pos.mpr ((mem i).1 hi)) _ (favorableSurplus_pos M) fits.le
  let d : Rule J := fun i => if M.product i < M.outside then x i else 1
  have full (i) (hi : M.outside ≤ M.product i) : (d i : ℝ) = 1 := by simp [d,hi.not_gt]
  have low (i) (hi : M.product i < M.outside) : d i = x i := ite_eq_left hi
  refine ⟨d,j,(mem j).1 hj,by rw [low _ ((mem j).1 hj)]; exact hpos,?_,full,?_,?_,?_⟩
  · rw [surplus_knapsack M (ruleVector d) full]
    exact sub_eq_zero.mpr (budget.symm.trans (Finset.sum_congr rfl fun i hi => by
      rw [ruleVector,low i ((mem i).1 hi)]))
  · intro i ne
    rcases lt_or_ge (M.product i) M.outside with hi|hi
    · rw [low i hi]
      exact (order i ((mem i).2 hi)).1 ne
    exact .inr (full i hi)
  · intro i hi
    rw [low i hi]
    exact (order i ((mem i).2 hi)).2.1
  · intro i hi
    rw [low i hi]
    exact (order i ((mem i).2 hi)).2.2

theorem fractionalCount_of_binary_elsewhere {d : Rule J} {j : Fin J}
    (h : ∀ i, i ≠ j → (d i : ℝ) = 0 ∨ (d i : ℝ) = 1) : fractionalCount d ≤ 1 := by
  have sub : fractionalCoordinates (ruleVector d) ⊆ {j} := by
    intro i hi
    obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_singleton.mpr (by
      by_contra hn
      exact (h i hn).elim hl.ne' hu.ne)
  exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton j)

namespace GreedySales
variable {M : Market J} {d : Rule J} {j : Fin J}

theorem sparse (h : GreedySales M d j) : fractionalCount d ≤ 1 :=
  fractionalCount_of_binary_elsewhere h.binary

theorem sorted (h : GreedySales M d j) (i k : Fin J)
    (hi : M.product i < M.outside) (hk : M.product k < M.outside)
    (horder : marginRatio M k < marginRatio M i) (hs : 0 < (d k : ℝ)) :
    (d i : ℝ) = 1 := by
  have hkj := le_of_not_gt (fun hl => hs.ne' (h.lower k hk hl))
  exact h.higher i hi (hkj.trans_lt horder)

/-- The cutoff ratio is a nonnegative multiplier on the feedback constraint.
On each coordinate the chosen fraction maximizes the adjusted linear score. -/
theorem optimal (h : GreedySales M d j) : profit M (ruleVector d) = randomValue M := by
  let r := marginRatio M j
  have nonneg : 0 ≤ r := div_nonneg (M.margin_nonneg j) (sub_nonneg.mpr h.deficit.le)
  let a (i) := M.margin i + r * (M.product i - M.outside)
  have full (i) (ha : 0 < a i) : (d i : ℝ) = 1 := by
    rcases lt_or_ge (M.product i) M.outside with hi|hi
    · apply h.higher i hi
      apply (lt_div_iff₀ (sub_pos.mpr hi)).2
      unfold a at ha
      linarith only [ha]
    exact h.full i hi
  have zero (i) (ha : a i < 0) : (d i : ℝ) = 0 := by
    have hi : M.product i < M.outside := by
      by_contra! hge
      exact ha.not_ge (add_nonneg (M.margin_nonneg i) (mul_nonneg nonneg (sub_nonneg.mpr hge)))
    apply h.lower i hi
    apply (div_lt_iff₀ (sub_pos.mpr hi)).2
    unfold a at ha
    linarith only [ha]
  refine le_antisymm ((random_program_maximum M).2 ⟨_,⟨fun i => (d i).2,h.binding.ge⟩,rfl⟩) ?_
  obtain ⟨x,hx,hv⟩ := (random_program_maximum M).1
  have adj : (∑ i, a i * x i) ≤ ∑ i, a i * ruleVector d i := by
    apply Finset.sum_le_sum
    intro i _
    rw [ruleVector]
    rcases lt_trichotomy 0 (a i) with hi|hi|hi
    · rw [full i hi]
      exact mul_le_mul_of_nonneg_left (hx.1 i).2 hi.le
    · rw [← hi,zero_mul,zero_mul]
    rw [zero i hi]
    exact mul_le_mul_of_nonpos_left (hx.1 i).1 hi.le
  have adjust (z : Fin J → ℝ) : (∑ i, a i * z i) =
      (∑ i, M.margin i * z i) + r * surplus M M.outside z := by
    simp only [a,add_mul,mul_assoc,Finset.sum_add_distrib,surplus,Finset.mul_sum]
  rw [adjust,adjust,h.binding,mul_zero,add_zero] at adj
  rw [← hv]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (mul_nonneg nonneg hx.2)).trans adj)
    M.card_pos.le

end GreedySales
end CQL.Prominence
