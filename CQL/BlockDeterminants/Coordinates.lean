module

public import CQL.Critical.GenericCritical

/-!
# Free incidence coordinates

December 24, lines 2958–2978. Choose any one supported menu at every
class. The omitted deviation is minus the sum of all the others. The
formulas below allow empty free rows and a zero-dimensional free space.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical Finset
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

abbrev Entry (H : MenuSupport S) (i : S) := {ω : Menu H // i ∈ ω.val}
abbrev Omitted (H : MenuSupport S) := (i : S) → Entry H i

def chooseOmitted (H : MenuSupport S) : Omitted H :=
  fun i => Classical.choice (show Nonempty (Entry H i) from by
    obtain ⟨ω,h⟩ := menusFor_nonempty H i
    exact ⟨⟨ω,mem_menusFor.mp h⟩⟩)

abbrev Other (a : Omitted H) (i : S) := {ω : Entry H i // ω ≠ a i}
abbrev Free (a : Omitted H) := (i : S) × Other a i
abbrev Chart (a : Omitted H) := Rows (Plane S) (Free a)

def incidenceEquiv (H : MenuSupport S) : ((i : S) × Entry H i) ≃ Incidence H where
  toFun e := ⟨e.2.val,⟨e.1,e.2.property⟩⟩
  invFun e := ⟨e.2.val,⟨e.1,e.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem entry_sum {i : S} (f : Menu H → ℝ) :
    ∑ ω ∈ menusFor H i, f ω = ∑ ω : Entry H i, f ω.val :=
  sum_subtype (menusFor H i) (fun _ => mem_menusFor) f

variable (a : Omitted H)

theorem split_sum (i : S) (f : Entry H i → ℝ) :
    f (a i) + ∑ ω : Other a i, f ω.val = ∑ ω, f ω := by
  simpa using Fintype.sum_subtype_add_sum_subtype (· = a i) f

theorem free_card : Fintype.card (Free a) + Fintype.card S = Fintype.card (Incidence H) := by
  unfold Free
  rw [← Fintype.card_congr (incidenceEquiv H),Fintype.card_sigma,Fintype.card_sigma,
    show Fintype.card S = ∑ _ : S, 1 by simp,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : 0 < Fintype.card (Entry H i) := Fintype.card_pos_iff.mpr ⟨a i⟩
  unfold Other
  rw [Fintype.card_subtype_compl (· = a i),Fintype.card_subtype_eq]
  omega

theorem inactive_empty {i : S} (hi : ¬Active H i) : IsEmpty (Other a i) :=
  ⟨fun ω => ω.property (Subtype.ext (single_menu hi ω.val.property (a i).property))⟩

theorem active_nonempty {i : S} (hi : Active H i) : Nonempty (Other a i) := by
  obtain ⟨ω,τ,hω,hτ,hne⟩ := hi
  by_cases he : ω = (a i).val
  · exact ⟨⟨⟨τ,hτ⟩,fun ht => hne (he.trans (congrArg Subtype.val ht).symm)⟩⟩
  exact ⟨⟨⟨ω,hω⟩,fun ht => he (congrArg Subtype.val ht)⟩⟩

def restoreRow (x : Free a → ℝ) (i : S) (ω : Entry H i) : ℝ :=
  if h : ω = a i then -∑ τ : Other a i, x ⟨i,τ⟩ else x ⟨i,⟨ω,h⟩⟩

@[simp] theorem restoreRow_other (x : Free a → ℝ) (i : S) (ω : Other a i) :
    restoreRow a x i ω.val = x ⟨i,ω⟩ := by simp [restoreRow,ω.property]

theorem sum_restoreRow (x : Free a → ℝ) (i : S) : ∑ ω, restoreRow a x i ω = 0 := by
  rw [← split_sum a i]
  simp only [restoreRow_other]
  simp [restoreRow]

/-- Ambient sensitivity is real so that the coordinate functions extend
smoothly across the endpoint. -/
def Z (w : Plane S) (ω : Finset S) := ∑ i ∈ ω, Real.exp (w.2 * w.1 i)

theorem Z_pos (w : Plane S) (ω : Menu H) : 0 < Z w ω.val :=
  sum_pos (fun _ _ => Real.exp_pos _) (H.menu_ne _ ω.property)

def weight (m : PositiveSimplex (Menu H)) (w : Plane S) (i : S) (ω : Entry H i) : ℝ :=
  (m.val ω.val / Z w ω.val.val) /
    ∑ τ : Entry H i, m.val τ.val / Z w τ.val.val

theorem weight_den_pos (m : PositiveSimplex (Menu H)) (w : Plane S) (i : S) :
    0 < ∑ τ : Entry H i, m.val τ.val / Z w τ.val.val :=
  sum_pos (fun τ _ => div_pos (m.property.1 _) (Z_pos w τ.val))
    ⟨chooseOmitted H i,mem_univ _⟩

theorem weight_pos (m : PositiveSimplex (Menu H)) (w : Plane S) (i : S) (ω : Entry H i) :
    0 < weight m w i ω :=
  div_pos (div_pos (m.property.1 _) (Z_pos _ _)) (weight_den_pos _ _ _)

def masses (T : ReducedTree S) : PositiveSimplex (Menu T.support) :=
  ⟨T.parameters.mass,T.parameters.mass_pos,T.parameters.sum_mass⟩

theorem weight_eq (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (i : S)
    (ω : Entry T.support i) :
    weight (masses T) (v,β) i ω = conditionalWeight T β v i ω.val := by
  have he (τ : Entry T.support i) :
      T.parameters.mass τ.val * logit β v τ.val.val i =
        T.parameters.mass τ.val / Z (v,β) τ.val.val * Real.exp ((β:ℝ) * v i) := by
    rw [logit_of_mem _ _ τ.property]
    change _ = _ / logitDenom β v τ.val.val * _
    ring
  unfold conditionalWeight propensity selectionMass
  rw [he,entry_sum]
  change _ = _ / ∑ τ : Entry T.support i, T.parameters.mass τ.val * logit β v τ.val.val i
  simp_rw [he]
  rw [← sum_mul,mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rfl

def deviation (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (i : S) (ω : Entry T.support i) :=
  conditionalWeight T β v i ω.val * (payoff0 T ω.val.val i - v i)

theorem sum_deviation (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (i : S) :
    ∑ ω, deviation T β v i ω = assessment T β v i - v i := by
  unfold deviation
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,assessment_eq_weightedSum,entry_sum,
    ← entry_sum (i := i) (conditionalWeight T β v i),sum_conditionalWeight,one_mul]

def extract (p : Parameters H) (β : Sensitivity) (v : Valuation S) : Free a → ℝ :=
  fun e => deviation ⟨H,p⟩ β v e.1 e.2.val

def recover (m : PositiveSimplex (Menu H)) (x : Chart a) (e : Incidence H) : ℝ :=
  let i := e.2.val
  let ω : Entry H i := ⟨e.1,e.2.property⟩
  x.1.1 i + restoreRow a x.2 i ω / weight m x.1 i ω

theorem restore_extract {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) (i : S) (ω : Entry H i) :
    restoreRow a (extract a p β v) i ω = deviation ⟨H,p⟩ β v i ω := by
  have hz := sum_deviation ⟨H,p⟩ β v i
  rw [← split_sum a i,← (show v = assessment ⟨H,p⟩ β v from hv),sub_self] at hz
  by_cases h : ω = a i
  · rw [restoreRow,dite_eq_left h,h]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  rw [restoreRow,dite_eq_right h]
  rfl

theorem recover_extract {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) :
    recover a (masses ⟨H,p⟩) ((v,β),extract a p β v) = p.payoff := by
  funext e
  let T : ReducedTree S := ⟨H,p⟩
  let ω : Entry H e.2.val := ⟨e.1,e.2.property⟩
  have hp := (conditionalWeight_pos_iff T β v e.2.val e.1).mpr e.2.property
  change v e.2.val + restoreRow a (extract a p β v) e.2.val ω /
    weight (masses T) (v,β) e.2.val ω = _
  rw [restore_extract a hv,weight_eq,deviation]
  change v e.2.val + conditionalWeight T β v e.2.val e.1 *
    (payoff0 T e.1.val e.2.val - v e.2.val) / conditionalWeight T β v e.2.val e.1 = _
  rw [mul_div_cancel_left₀ _ hp.ne',payoff0_of_mem T e.1.property e.2.property,add_sub_cancel]

theorem recover_deviation (m : PositiveSimplex (Menu H)) (β : Sensitivity)
    (v : Valuation S) (x : Free a → ℝ) (i : S) (ω : Entry H i) :
    deviation ⟨H,table m (recover a m ((v,β),x))⟩ β v i ω = restoreRow a x i ω := by
  let T : ReducedTree S := ⟨H,table m (recover a m ((v,β),x))⟩
  rw [deviation,payoff0_of_mem T ω.val.property ω.property,← weight_eq]
  change weight m (v,β) i ω * (v i + restoreRow a x i ω / weight m (v,β) i ω - v i) = _
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (weight_pos _ _ _ _).ne']

theorem recover_sve (m : PositiveSimplex (Menu H)) (β : Sensitivity)
    (v : Valuation S) (x : Free a → ℝ) :
    IsSVE ⟨H,table m (recover a m ((v,β),x))⟩ β v := by
  let T : ReducedTree S := ⟨H,table m (recover a m ((v,β),x))⟩
  change v = assessment T β v
  funext i
  symm
  rw [← sub_eq_zero,← sum_deviation]
  exact (sum_congr rfl fun ω _ => recover_deviation a m β v x i ω).trans (sum_restoreRow a x i)

theorem extract_recover (m : PositiveSimplex (Menu H)) (β : Sensitivity)
    (v : Valuation S) (x : Free a → ℝ) :
    extract a (table m (recover a m ((v,β),x))) β v = x := by
  funext e
  exact (recover_deviation a m β v x e.1 e.2.val).trans (restoreRow_other a x _ _)

end CQL.BlockDeterminants
