module

public import CQL.Prominence.PolicyReduction
public import Mathlib.Topology.Order.IsLUB

/-! G.13, pp. 124–125. Finite-sensitivity maxima with the frequency tie-break,
attained limiting optima and pointwise replacement of approximating sequences. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Prominence

variable {J : ℕ}
abbrev Fraction := Set.Icc (0 : ℝ) 1

def permitted (cap : Option Fraction) (τ : Rule J) : Prop :=
  match cap with | none => True | some ρ => frequency τ ≤ (ρ : ℝ)

def policyMax (f : Rule J → ℝ) (cap : Option Fraction) (τ : Rule J) : Prop :=
  permitted cap τ ∧ ∀ z, permitted cap z → f z ≤ f τ

def selectedMax (f : Rule J → ℝ) (cap : Option Fraction) (τ : Rule J) : Prop :=
  policyMax f cap τ ∧ ∀ z, policyMax f cap z → frequency τ ≤ frequency z

def supportBound (share : Fraction) (cap : Option Fraction) : ℕ :=
  if (share : ℝ) = 0 ∨ cap = none then 1 else 2

def policyValue (f : Rule J → ℝ) (cap : Option Fraction) : ℝ := sSup (f '' {τ | permitted cap τ})

@[fun_prop] theorem continuous_frequency : Continuous (frequency (J := J)) := by unfold frequency mean; fun_prop

@[fun_prop] theorem continuous_promotedMass (M : Market J) : Continuous (promotedMass M) := by unfold promotedMass mean; fun_prop

theorem continuous_family_value {M : Market J} {v : BranchFamily J} (hv : IsFamily M v) (β : Sensitivity) :
    Continuous (fun τ => v τ β) := by
  have hc (w : ℝ) : Continuous (fun z => residual M z β w) := by
    unfold residual
    exact continuous_const.add (((continuous_frequency.mul_const w).sub (continuous_promotedMass M)).mul_const _)
  apply continuous_iff_continuousAt.mpr
  intro τ
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hneg : residual M τ β a < 0 := ((residual_strictMono M τ β) ha).trans_eq ((residual_zero_iff _ _ _ _).2 (hv τ β))
    filter_upwards [(hc a).continuousAt.eventually (eventually_lt_nhds hneg)] with z hz
    exact (residual_strictMono M z β).lt_iff_lt.mp (hz.trans_eq ((residual_zero_iff _ _ _ _).2 (hv z β)).symm)
  · intro a ha
    have hpos : 0 < residual M τ β a := ((residual_zero_iff _ _ _ _).2 (hv τ β)).symm.trans_lt ((residual_strictMono M τ β) ha)
    filter_upwards [(hc a).continuousAt.eventually (eventually_gt_nhds hpos)] with z hz
    exact (residual_strictMono M z β).lt_iff_lt.mp (((residual_zero_iff _ _ _ _).2 (hv z β)).trans_lt hz)

theorem continuous_finite_profit {M : Market J} {v : BranchFamily J} (hv : IsFamily M v) (share : ℝ) (β : Sensitivity) :
    Continuous (populationProfit M v share (some β)) := by
  have hc := continuous_family_value hv β
  have expc : Continuous (expValue β) := by unfold expValue; fun_prop
  have hA : Continuous (promotedRate M β) := expc.div (expc.add continuous_const)
    (fun x => (add_pos (expValue_pos β x) (expValue_pos β _)).ne')
  have hB : Continuous (competitiveRate M β) := expc.div ((expc.add continuous_const).add continuous_const)
    (fun x => (fullDenom_pos M β x).ne')
  have hp (A B : Fin J → Rule J → ℝ) (ha : ∀ i, Continuous (A i)) (hb : ∀ i, Continuous (B i)) :
      Continuous (fun τ : Rule J => profit M (fun i => sales τ (A i τ) (B i τ) i)) := by
    unfold profit mean sales
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun τ : Rule J => (τ i : ℝ)) := continuous_subtype_val.comp (continuous_apply i)
    exact continuous_const.mul ((hi.mul (ha i)).add ((continuous_const.sub hi).mul (hb i)))
  exact (continuous_const.mul (hp _ _ (fun _ => hA.comp hc) (fun _ => hB.comp hc))).add
    (continuous_const.mul (hp _ _ (fun _ => continuous_const) (fun _ => continuous_const)))

private theorem zero_rule_permitted (cap : Option Fraction) : permitted cap (fun _ : Fin J => ⟨0,by norm_num,by norm_num⟩) := by
  cases cap with
  | none => trivial
  | some ρ => simpa [permitted,frequency,mean] using ρ.property.1

private theorem selected_continuous {f : Rule J → ℝ} (hf : Continuous f) (cap : Option Fraction) :
    ∃ τ, selectedMax f cap τ := by
  let K := {τ : Rule J | permitted cap τ}
  have hK : IsCompact K := by
    cases cap with
    | none => simpa [K,permitted] using (isCompact_univ : IsCompact (univ : Set (Rule J)))
    | some ρ => exact (isClosed_le continuous_frequency continuous_const).isCompact
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn ⟨_,zero_rule_permitted cap⟩ hf.continuousOn
  let F := K ∩ f ⁻¹' {f x}
  have hF : IsCompact F := hK.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨z,⟨hz,he⟩,hl⟩ := hF.exists_isMinOn ⟨x,hx,rfl⟩ continuous_frequency.continuousOn
  change f z = f x at he
  exact ⟨z,⟨hz,fun y hy => (hm hy).trans_eq he.symm⟩, fun y hy => hl ⟨hy.1,le_antisymm (hm hy.1) (hy.2 x hx)⟩⟩

/-- All-fine profit is affine everywhere, so fixing just the frequency suffices under any cap. -/
theorem fine_frequency_improvement (M : Market J) (v : BranchFamily J) (e : Evaluation) (τ : Rule J) :
    ∃ z : Rule J, fractionalCount z ≤ 1 ∧ frequency z = frequency τ ∧
      populationProfit M v 0 e τ ≤ populationProfit M v 0 e z := by
  let c := profitSlope M 0 e 0 0
  obtain ⟨z,he,hn,hm,_⟩ := sparse_moment_rule (k := 1) (fun _ => weightedPolicy 1) c 0 τ
  have ha (y : Rule J) : populationProfit M v 0 e y = c (ruleVector y) + profitIntercept M 0 e 0 := by
    simpa only [populationProfit,zero_mul,zero_add] using profit_fixed_rates M y 0 e 0 0
  exact ⟨z,hn,by simpa only [weightedPolicy_one] using he 0,
    by rw [ha,ha]; exact add_le_add (hm τ (fun _ => rfl)) le_rfl⟩

/-- At every finite or limiting evaluation an all-fine population has a selected
maximum on each capped (or uncapped) policy set, attained with at most one
fractional coordinate. At share zero the result is independent of the coarse branch. -/
theorem fine_sparse_optimum (M : Market J) (v : BranchFamily J) (e : Evaluation)
    (cap : Option Fraction) :
    ∃ τ, selectedMax (populationProfit M v 0 e) cap τ ∧ fractionalCount τ ≤ 1 := by
  have hc : Continuous (populationProfit M v 0 e) := by
    change Continuous (fun τ : Rule J => populationProfit M v 0 e τ)
    simp only [populationProfit,zero_mul,zero_add,sub_zero,one_mul]
    unfold profit mean fineSales sales
    fun_prop
  obtain ⟨τ,hτ⟩ := selected_continuous hc cap
  obtain ⟨z,hn,ht,hi⟩ := fine_frequency_improvement M v e τ
  have hz : permitted cap z := by
    cases cap with
    | none => trivial
    | some ρ => exact ht.le.trans hτ.1.1
  refine ⟨z,⟨⟨hz,fun y hy => (hτ.1.2 y hy).trans hi⟩,fun y hy => ht.le.trans (hτ.2 y hy)⟩,hn⟩

theorem sparse_cap_improvement {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : Fraction) (e : Evaluation) (cap : Option Fraction) (τ : Rule J) (hp : permitted cap τ) :
    ∃ z : Rule J, permitted cap z ∧ fractionalCount z ≤ supportBound share cap ∧
      populationProfit M v share e τ ≤ populationProfit M v share e z ∧
      (populationProfit M v share e τ = populationProfit M v share e z → frequency z ≤ frequency τ) := by
  cases cap with
  | none =>
    obtain ⟨z,hn,hm,ht⟩ := one_state_improvement hv (share : ℝ) e τ
    exact ⟨z,trivial,by simpa [supportBound] using hn,hm,ht⟩
  | some ρ =>
    change frequency τ ≤ ρ.val at hp
    by_cases h : (share : ℝ) = 0
    · obtain ⟨z,hn,ht,hm⟩ := fine_frequency_improvement M v e τ
      exact ⟨z,ht.le.trans hp,by simpa [supportBound,h] using hn,by simpa [h] using hm,fun _ => ht.le⟩
    · obtain ⟨z,hn,ht,hm⟩ := two_state_improvement hv (share : ℝ) e τ
      exact ⟨z,ht.1.le.trans hp,by simpa [supportBound,h] using hn,hm,fun _ => ht.1.le⟩

theorem attained_sparse_optimum {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : Fraction) (e : Evaluation) (cap : Option Fraction) (τ : Rule J)
    (hm : policyMax (populationProfit M v share e) cap τ) :
    let f := populationProfit M v share e
    ∃ z, policyMax f cap z ∧ fractionalCount z ≤ supportBound share cap ∧
      (selectedMax f cap τ → selectedMax f cap z ∧ frequency z = frequency τ) := by
  obtain ⟨z,hp,hn,hi,ht⟩ := sparse_cap_improvement hv share e cap τ hm.1
  have he := le_antisymm hi (hm.2 z hp)
  have hz : policyMax (populationProfit M v share e) cap z := ⟨hp,fun y hy => (hm.2 y hy).trans hi⟩
  refine ⟨z,hz,hn,fun hs => ?_⟩
  have eqn := le_antisymm (ht he) (hs.2 z hz)
  exact ⟨⟨hz,fun y hy => eqn.le.trans (hs.2 y hy)⟩,eqn⟩

theorem finite_sparse_optimum {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : Fraction) (cap : Option Fraction) (β : Sensitivity) : ∃ τ,
    selectedMax (populationProfit M v share (some β)) cap τ ∧ fractionalCount τ ≤ supportBound share cap := by
  obtain ⟨τ,ht⟩ := selected_continuous (continuous_finite_profit hv share β) cap
  obtain ⟨z,_,hn,hm⟩ := attained_sparse_optimum hv share (some β) cap τ ht.1
  exact ⟨z,(hm ht).1,hn⟩

end CQL.Prominence
