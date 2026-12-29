module

public import CQL.Equilibrium.SingletonPositiveLimits

/-! A direct uniqueness argument for the selected limit in the
full-menu, inclusion-monotone case. The positive limiting grand-menu
distribution determines every row by the ordinary common logit odds. -/
@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def grand {m : ℝ} (full : MonotoneMenus T m) : Menu T.support := ⟨univ,full.full _ (classes_nonempty T)⟩

def GrandOdds {m : ℝ} (full : MonotoneMenus T m) (q : ChoiceProfile T.support) : Prop :=
  ∀ (ω : Menu T.support) (i j : S), i ∈ ω.val → j ∈ ω.val →
    q.val ω i * q.val (grand T full) j = q.val ω j * q.val (grand T full) i

theorem grandOdds_of_limit {m : ℝ} (full : MonotoneMenus T m) {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    {q : ChoiceProfile T.support} (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) :
    GrandOdds T full q := by
  intro ω i j hi hj
  let G := grand T full
  have lim (ν : Menu T.support) (s : S) : Tendsto (fun n => logit (b n) (u n) ν.val s) atTop (𝓝 (q.val ν s)) :=
    ((continuous_choiceProfile_entry ν s).tendsto q).comp hq
  exact tendsto_nhds_unique_of_forall ((lim ω i).mul (lim G j)) ((lim ω j).mul (lim G i))
    (fun n => logit_cross_products T (b n) (u n) ω G hi hj (mem_univ i) (mem_univ j))

theorem grand_formula {m : ℝ} (full : MonotoneMenus T m) (q : ChoiceProfile T.support)
    (odds : GrandOdds T full q) (pos : ∀ s, 0 < q.val (grand T full) s) (ω : Menu T.support) (s : S) (hs : s ∈ ω.val) :
    q.val ω s = q.val (grand T full) s / ∑ t ∈ ω.val, q.val (grand T full) t := by
  apply (eq_div_iff (sum_pos (fun t _ => pos t) ⟨s,hs⟩).ne').2
  rw [mul_sum, sum_congr rfl (fun t ht => odds ω s t hs ht), ← sum_mul,q.sum_row ω,one_mul]

/-- At the largest grand-row likelihood ratio, the focal class's share rises
weakly in every row, and strictly in the grand row. -/
theorem improved_class {m : ℝ} (full : MonotoneMenus T m) (q r : ChoiceProfile T.support)
    (qo : GrandOdds T full q) (ro : GrandOdds T full r)
    (qp : ∀ s, 0 < q.val (grand T full) s) (rp : ∀ s, 0 < r.val (grand T full) s)
    (different : q.val (grand T full) ≠ r.val (grand T full)) :
    ∃ s, r.val (grand T full) s < q.val (grand T full) s ∧ ∀ ω, r.val ω s ≤ q.val ω s := by
  let G := grand T full
  have improved : ∃ t, r.val G t < q.val G t := by
    by_contra! hle
    obtain ⟨k,hk⟩ := Function.ne_iff.mp different
    have hsum := sum_lt_sum (fun s (_ : s ∈ (univ : Finset S)) => hle s) ⟨k,mem_univ _,lt_of_le_of_ne (hle k) hk⟩
    rw [q.sum_row_univ G,r.sum_row_univ G] at hsum
    exact hsum.false
  obtain ⟨t,ht⟩ := improved
  obtain ⟨s,_,hmax⟩ := univ.exists_max_image (fun j => q.val G j / r.val G j) (classes_nonempty T)
  refine ⟨s,(one_lt_div (rp s)).mp (((one_lt_div (rp t)).mpr ht).trans_le (hmax t (mem_univ _))),fun ω => ?_⟩
  by_cases hs : s ∈ ω.val
  · rw [grand_formula T full r ro rp ω s hs,grand_formula T full q qo qp ω s hs]
    apply (div_le_div_iff₀ (sum_pos (fun j _ => rp j) ⟨s,hs⟩) (sum_pos (fun j _ => qp j) ⟨s,hs⟩)).2
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    change r.val G s * q.val G j ≤ q.val G s * r.val G j
    rw [mul_comm (r.val G s)]
    exact (div_le_div_iff₀ (rp j) (rp s)).mp (hmax j (mem_univ _))
  · rw [q.of_notMem ω hs,r.of_notMem ω hs]

end CQL.HighSingleton
