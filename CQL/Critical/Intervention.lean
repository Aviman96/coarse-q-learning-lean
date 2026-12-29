module

public import CQL.Equilibrium.HighSingleton

/-!
# Classes with more than one supported menu

An available label identifies its menu from its entire logit response.
Indeed the row of its derivative recovers all the other probabilities.
Consequently any available rival can have different shares on two
menus containing an active class.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

def Active (H : MenuSupport S) (i : S) : Prop :=
  ∃ ω τ : Menu H, i ∈ ω.val ∧ i ∈ τ.val ∧ ω ≠ τ

def Together (H : MenuSupport S) (i j : S) : Prop :=
  ∃ ω : Menu H, i ∈ ω.val ∧ j ∈ ω.val

theorem Together.symm (h : Together H i j) : Together H j i := by
  obtain ⟨ω,hi,hj⟩ := h
  exact ⟨ω,hj,hi⟩

theorem Together.same (H : MenuSupport S) (i : S) : Together H i i := by
  obtain ⟨ω,h⟩ := menusFor_nonempty H i
  exact ⟨ω,mem_menusFor.mp h,mem_menusFor.mp h⟩

theorem recover_menu {ω τ : Finset S} (hj : j ∈ ω)
    (h : ∀ v, logit 1 v ω j = logit 1 v τ j) : ω = τ := by
  have he : (fun v => logit 1 v ω j) = fun v => logit 1 v τ j := funext h
  have hp := (logit_pos_iff 1 (0:Valuation S) ω j).mpr hj
  ext k
  have hd := logit_partial 1 (0:Valuation S) ω j k
  rw [he,logit_partial,← h (0:Valuation S)] at hd
  have hk := sub_right_inj.mp (mul_left_cancel₀ (mul_ne_zero
    (by norm_num : ((1:Sensitivity):ℝ) ≠ 0) hp.ne') hd)
  rw [← logit_pos_iff 1 (0:Valuation S),← logit_pos_iff 1 (0:Valuation S),hk]

theorem varying (ha : Active H i) (hp : Together H i j) :
    ∃ (v : Valuation S) (ω τ : Menu H), i ∈ ω.val ∧ i ∈ τ.val ∧
      logit 1 v ω.val j ≠ logit 1 v τ.val j := by
  obtain ⟨ω,hi,hj⟩ := hp
  obtain ⟨τ,σ,ht,hs,hne⟩ := ha
  by_contra! h
  have ht' : ω = τ := Subtype.ext (recover_menu hj fun v => h v ω τ hi ht)
  have hs' : ω = σ := Subtype.ext (recover_menu hj fun v => h v ω σ hi hs)
  exact hne (ht'.symm.trans hs')

theorem single_menu (ha : ¬Active H i) {ω τ : Menu H} (hi : i ∈ ω.val) (ht : i ∈ τ.val) :
    ω = τ :=
  Classical.byContradiction fun h => ha ⟨ω,τ,hi,ht,h⟩

end CQL.Critical
