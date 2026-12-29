module

public import CQL.Equilibrium.HighSingletonTies

/-! Comparing two arbitrary ordinary VE using their actual competitive
selection frequencies and the singleton payoff bound. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem singletonMass_le_selection (h : Assumptions T) (q : ChoiceProfile T.support) (s : S) :
    mass0 T {s} ≤ selectionMass T q s := by
  let row := singletonRow T h s
  rw [selectionMass_eq_sum_univ,mass0_of_mem T (h.singleton s)]
  have he := single_le_sum (f := fun ω : Menu T.support => T.parameters.mass ω * q.val ω s)
    (fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s)) (mem_univ row)
  rwa [single_probability T h q s,mul_one] at he

/-- If all additional samples come from competitive rows below a rival VE's
own class valuation, a strict increase in one such row lowers the assessment. -/
theorem lower_value_of_higher_shares (h : Assumptions T) {z : ℝ} {v w : Valuation S}
    {q r : ChoiceProfile T.support} (hq : IsVE (shift T z) v q) (hr : IsVE (shift T z) w r)
    (s : S) (hu : high T h s < w s) (order : ∀ ν, r.val ν s ≤ q.val ν s)
    (ω : Menu T.support) (hw : ω ∈ competitive T s) (strict : r.val ω s < q.val ω s) :
    v s < w s := by
  let f := fun ν : Menu T.support =>
    T.parameters.mass ν * (q.val ν s-r.val ν s) * (payoff0 (shift T z) ν.val s - w s)
  have pay (ν : Menu T.support) (hn : ν ∈ competitive T s) : payoff0 (shift T z) ν.val s < w s := by
    rw [shifted_competitive T hn z]
    exact (le_sup' (fun k : Menu T.support => payoff0 T k.val s) hn).trans_lt hu
  have nonpos (ν : Menu T.support) (hν : ν ∈ menusFor T.support s) : f ν ≤ 0 := by
    by_cases he : ν.val = {s}
    · have eq : ν = singletonRow T h s := Subtype.ext he
      simp [f,eq,single_probability T h]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (T.parameters.mass_pos ν).le (sub_nonneg.mpr (order ν)))
        (sub_nonpos.mpr (pay ν (competitive_of_ne_singleton T (mem_menusFor.mp hν) he)).le)
  have neg : ∑ ν ∈ menusFor T.support s, f ν < 0 := by
    have hw' : ω ∈ menusFor T.support s := mem_menusFor.mpr ((mem_competitive T).mp hw).1
    have hs : f ω < 0 := mul_neg_of_pos_of_neg (mul_pos (T.parameters.mass_pos ω) (sub_pos.mpr strict))
      (sub_neg.mpr (pay ω hw))
    simpa only [sum_const_zero] using sum_lt_sum nonpos ⟨ω,hw',hs⟩
  have sumEq : ∑ ν ∈ menusFor T.support s, f ν =
      (profileRewardMass (shift T z) q s - selectionMass T q s*w s) -
      (profileRewardMass (shift T z) r s - selectionMass T r s*w s) := by
    simp only [profileRewardMass,selectionMass,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro ν _
    dsimp only [f,shift,singletonShift]
    ring
  rw [sumEq,← hq.2 s,← hr.2 s] at neg
  change v s * selectionMass T q s - selectionMass T q s*w s - (w s*selectionMass T r s-selectionMass T r s*w s) < 0 at neg
  have hd := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  apply (mul_lt_mul_iff_left₀ hd).mp
  linarith only [neg]

end CQL.HighSingleton
