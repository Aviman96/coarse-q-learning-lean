module

public import CQL.Examples.IntermediateFaces

/-!
# Every nearby ordinary valuation equilibrium is totally indifferent

For any two strictly ordered valuations compare a third coordinate.
Either the upper class must win both of its binary contests, or the
lower class must lose both. Signed balances separate the two classes
with slack independent of every free tie probability.
-/

@[expose] public section
noncomputable section
namespace CQL.IntermediateSingleton
open Set Filter
open scoped Topology

private theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide

private theorem separate {p : Parameters support} {v : Valuation (Fin 3)}
    {q : ChoiceProfile support} (hv : IsVE (atTable p) v q)
    {s j : Fin 3} (h : v j < v s) (c : ℝ)
    (hu : signed p q s c < 0) (hl : 0 < signed p q j c) : False := by
  rw [equilibrium_signed hv] at hu hl
  rcases le_total c (v s) with hs | hs
  · exact hu.not_ge (mul_nonneg (sub_nonneg.mpr hs) (selectionMass_nonneg _ _ _))
  · exact hl.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.le.trans hs))
      (selectionMass_nonneg _ _ _))

private theorem neg_of_margin {x y : ℝ} (h : |x - y| < 1 / 100) (hm : 61 * y ≤ -1) :
    x < 0 := by linarith [(abs_lt.mp h).2]

private theorem pos_of_margin {x y : ℝ} (h : |x - y| < 1 / 100) (hm : 1 ≤ 61 * y) :
    0 < x := by linarith [(abs_lt.mp h).1]

theorem all_equal_near :
    ∀ᶠ p in 𝓝 (tree.parameters : Parameters support),
      ∀ (v : Valuation (Fin 3)) (q : ChoiceProfile support),
        IsVE (atTable p) v q → ∀ i j, v i = v j := by
  have he : (0:ℝ) < 1 / 100 := by norm_num
  filter_upwards [perturb_signed (H := support) tree.parameters (9/20) he,
    perturb_signed (H := support) tree.parameters (3/4) he] with p h₁ h₂ v q hv
  have hno (s j : Fin 3) : ¬ v j < v s := by
    intro h
    have hsj : s ≠ j := fun e => h.ne (congrArg v e.symm)
    obtain ⟨k,hsk,hjk⟩ := third s j hsj
    have hw := wins hv.1 h
    have hl := loses hv.1 h (paired j s) (by simp [paired])
    have ht := loses hv.1 h wholeRow (Finset.mem_univ _)
    have hu := q.le_one wholeRow s
    by_cases hk : v k < v s
    · have hkw := wins hv.1 hk
      have es := signed_center q (9/20) hsj hsk hjk
      have ej := signed_center q (9/20) hsj.symm hjk hsk
      rw [hw,hkw] at es
      rw [hl,ht] at ej
      apply separate hv h (9/20)
      · refine neg_of_margin (h₁ s q) ?_
        refine es.trans_le ?_
        linarith only [hu]
      · refine pos_of_margin (h₁ j q) ?_
        refine le_trans ?_ ej.ge
        linarith only [q.le_one (paired j k) j]
    · have hkl := loses hv.1 (h.trans_le (le_of_not_gt hk)) (paired j k) (by simp [paired])
      have es := signed_center q (3/4) hsj hsk hjk
      have ej := signed_center q (3/4) hsj.symm hjk hsk
      rw [hw] at es
      rw [hl,hkl,ht] at ej
      apply separate hv h (3/4)
      · refine neg_of_margin (h₂ s q) ?_
        refine es.trans_le ?_
        linarith only [hu,q.nonneg (paired s k) s]
      · refine pos_of_margin (h₂ j q) ?_
        refine le_trans ?_ ej.ge
        norm_num
  exact fun i j => le_antisymm (le_of_not_gt (hno i j)) (le_of_not_gt (hno j i))

end CQL.IntermediateSingleton
