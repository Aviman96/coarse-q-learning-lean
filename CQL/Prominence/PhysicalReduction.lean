module

public import CQL.Prominence.PhysicalMarket
public import CQL.Dynamics.TreeRelabel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! G.1, physical pp. 104–105. The active classes, all reduced masses and
supported conditional rewards of the stationary physical market. -/

@[expose] public section
noncomputable section
namespace CQL.Prominence.Physical
variable {J : ℕ} (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J))

theorem active (s : Fin 3) : s ∈ (market M τ K).activeLabels ↔ s ≠ 1 ∨ frequency τ < 1 := by
  rw [ObjectiveModel.mem_activeLabels_iff_pos_availability, Finset.sum_filter]
  change 0 < (∑ ψ, if s ∈ ψ.val.image classOf then menuMass τ ψ else 0) ↔ _
  have g := sum_menuMass τ (fun ψ => if s ∈ ψ.val.image classOf then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,promoted_image,competitive_image,Finset.mem_univ,ite_true] at g
  rw [g]
  fin_cases s
  · simp [promotedMenu,mean_const M]
  · simp [promotedMenu,mean_complement M τ]
  · simp [promotedMenu,mean_const M]

def rowPay (w : Finset (Fin 3)) (s : Fin 3) : ℝ :=
  if s = 0 then if w = promotedMenu then promotedMean M τ else competitiveMean M τ
  else if s = 1 then M.competitor else M.outside

theorem row_supported (w : Menu (market M τ K).reducedTree.support) :
    (market M τ K).originalMenu w.val = promotedMenu ∨ (market M τ K).originalMenu w.val = Finset.univ := by
  have hp := (mass0_pos_iff (market M τ K).reducedTree w.val).2 w.property
  rw [reduced_mass,rowMass] at hp
  by_contra! h
  simp [h.1,h.2] at hp

theorem reduced_payoff (w : Menu (market M τ K).reducedTree.support)
    (s : (market M τ K).ActiveClass) (hs : s ∈ w.val) :
    payoff0 (market M τ K).reducedTree w.val s = rowPay M τ ((market M τ K).originalMenu w.val) s.val := by
  let D := market M τ K
  by_cases h : s.val = 0
  · rw [D.reduced_incidence_mean w.property hs, ← D.reduced_mass0, reduced_mass]
    change (∑ ψ : PhysicalMenu (Alternative J) with ψ.val.image classOf = D.originalMenu w.val,
      menuMass τ ψ * physicalMean K (utility M) ψ s.val) / _ = _
    rw [h,raw_fiber]
    simp_rw [(fun i => (utilities M K i).1), (fun i => (utilities M K i).2.2.1)]
    rcases row_supported M τ K w with hw | hw
    · change D.originalMenu w.val = promotedMenu at hw
      simp [D] at hw ⊢
      simp [hw,rowPay,rowMass,promotedMenu_ne_univ,promotedMean,promotedMass]
    · change D.originalMenu w.val = Finset.univ at hw
      simp [D] at hw ⊢
      simp [hw,rowPay,rowMass,promotedMenu_ne_univ.symm,competitiveMean,mean_product_complement M τ]
  · apply D.reduced_incidence_mean_of_class_mean _ w.property hs
    intro a ha
    change classOf a = s.val at ha
    change utility M a = _
    unfold rowPay
    split
    · rename_i h0; exact (h h0).elim
    rw [← ha]
    rcases a with j | j
    · exact (h ha.symm).elim
    · fin_cases j <;> rfl

def fullEquiv (h : frequency τ < 1) : (market M τ K).ActiveClass ≃ Fin 3 :=
  ⟨Subtype.val, fun s => ⟨s,(active M τ K s).mpr (Or.inr h)⟩, fun _ => rfl, fun _ => rfl⟩

theorem full_image (h : frequency τ < 1) (w : Finset (market M τ K).ActiveClass) :
    w.image (fullEquiv M τ K h) = (market M τ K).originalMenu w := by
  rw [ObjectiveModel.originalMenu,Finset.map_eq_image]
  rfl

theorem interior_relabel (_hT : 0 < frequency τ) (hT' : frequency τ < 1)
    {T : ReducedTree (Fin 3)} (hK : InteriorTree M τ T) :
    TableRelabel (market M τ K).reducedTree T (fullEquiv M τ K hT') := by
  constructor
  · intro w
    rw [reduced_mass,full_image,hK.1,rowMass]
    by_cases a : (market M τ K).originalMenu w = promotedMenu
    · simp [a,promotedMenu_ne_univ]
    · simp [a]
  · intro w i hi
    rw [reduced_payoff M τ K w i hi,full_image]
    change _ = payoff0 T _ i.val
    rcases row_supported M τ K w with hw | hw
    · have hmem : i.val ∈ promotedMenu := hw ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
      rw [hw]
      rcases (show i.val = 0 ∨ i.val = 2 by simpa [promotedMenu] using hmem) with hs | hs
      · rw [hs]; exact hK.2.1.symm
      · rw [hs]; exact hK.2.2.1.symm
    · rw [hw]
      generalize i.val = j
      fin_cases j
      · simpa [rowPay,promotedMenu_ne_univ.symm] using hK.2.2.2.1.symm
      · exact hK.2.2.2.2.1.symm
      · exact hK.2.2.2.2.2.symm

theorem zero_relabel (hT : frequency τ = 0) {T : ReducedTree (Fin 3)} (hK : SingleFullTree M T) :
    TableRelabel (market M τ K).reducedTree T (fullEquiv M τ K (hT ▸ zero_lt_one)) := by
  constructor
  · intro w
    rw [reduced_mass,full_image,hK.1,rowMass,hT]
    simp
  · intro w i hi
    rw [reduced_payoff M τ K w i hi,full_image]
    have hp := (mass0_pos_iff (market M τ K).reducedTree w.val).2 w.property
    rw [reduced_mass,rowMass,hT] at hp
    have hu : (market M τ K).originalMenu w.val = Finset.univ := by by_contra h; simp [h] at hp
    rw [hu,hK.2]
    change _ = fullVal M (mean M.product) i.val
    generalize i.val = j
    fin_cases j
    · simp [rowPay,promotedMenu_ne_univ.symm,competitiveMean,hT,promotedMass_of_frequency_zero M τ hT,fullVal]
    · rfl
    · rfl

def pairEmbed : Fin 2 ↪ Fin 3 := ⟨![0,2],by decide⟩

def pairEquiv (h : frequency τ = 1) : (market M τ K).ActiveClass ≃ Fin 2 where
  toFun i := if i.val = 0 then 0 else 1
  invFun j := ⟨pairEmbed j,(active M τ K _).mpr (.inl (by fin_cases j <;> decide))⟩
  left_inv i := by
    apply Subtype.ext
    have hn : i.val ≠ 1 := by simpa [h] using (active M τ K i.val).mp i.property
    change pairEmbed (if i.val = 0 then 0 else 1) = i.val
    generalize i.val = j at hn ⊢
    fin_cases j <;> first | rfl | exact (hn rfl).elim
  right_inv i := by fin_cases i <;> rfl

theorem pair_original (h : frequency τ = 1) (w : Finset (market M τ K).ActiveClass) :
    (w.image (pairEquiv M τ K h)).map pairEmbed = (market M τ K).originalMenu w := by
  change (w.image (pairEquiv M τ K h).toEmbedding).map pairEmbed = _
  rw [← Finset.map_eq_image,Finset.map_map,ObjectiveModel.originalMenu]
  congr 1
  ext i
  exact congrArg Fin.val (congrArg Subtype.val ((pairEquiv M τ K h).left_inv i))

theorem one_relabel (hT : frequency τ = 1) {T : ReducedTree (Fin 2)} (hK : SinglePairTree M T) :
    TableRelabel (market M τ K).reducedTree T (pairEquiv M τ K hT) := by
  have he (w : Finset (market M τ K).ActiveClass) :
      w.image (pairEquiv M τ K hT) = Finset.univ ↔ (market M τ K).originalMenu w = promotedMenu := by
    rw [← pair_original M τ K hT, ← show (Finset.univ : Finset (Fin 2)).map pairEmbed = promotedMenu by decide]
    exact (Finset.map_inj).symm
  constructor
  · intro w
    rw [reduced_mass,hK.1,rowMass,hT]
    simp [he w]
  · intro w i hi
    rw [reduced_payoff M τ K w i hi]
    have hp := (mass0_pos_iff (market M τ K).reducedTree w.val).2 w.property
    rw [reduced_mass,rowMass,hT] at hp
    have hu : (market M τ K).originalMenu w.val = promotedMenu := by by_contra h; simp [h] at hp
    rw [hu,(he _).mpr hu,hK.2]
    have hn : i.val ≠ 1 := by simpa [hT] using (active M τ K i.val).mp i.property
    change _ = pairVal M (mean M.product) (if i.val = 0 then 0 else 1)
    generalize i.val = j at *
    fin_cases j
    · simp [rowPay,promotedMean,hT,promotedMass_of_frequency_one M τ hT,pairVal]
    · exact (hn rfl).elim
    · rfl

end CQL.Prominence.Physical
