module

public import CQL.Prominence.Market
import Mathlib.Tactic.NormNum

/-!
# Supported menus of a fixed prominence rule

Appendix G, (G.2) and the endpoint reductions in G.1, PDF pp. 104–105.
At universal prominence the class type is the active pair H,O.
-/

@[expose] public section
noncomputable section

namespace CQL.Prominence
variable {J : ℕ}

-- Full labels are ordered H,C,O. The active pair at T=1 is ordered H,O.
def fullVal (M : Market J) (v : ℝ) : Valuation (Fin 3) := ![v, M.competitor, M.outside]
def pairVal (M : Market J) (v : ℝ) : Valuation (Fin 2) := ![v, M.outside]
def promotedMenu : Finset (Fin 3) := {0, 2}

def InteriorTree (M : Market J) (τ : Rule J) (K : ReducedTree (Fin 3)) : Prop :=
  (∀ ω, mass0 K ω = if ω = promotedMenu then frequency τ
    else if ω = Finset.univ then 1 - frequency τ else 0) ∧
  payoff0 K promotedMenu 0 = promotedMean M τ ∧ payoff0 K promotedMenu 2 = M.outside ∧
  payoff0 K Finset.univ 0 = competitiveMean M τ ∧
  payoff0 K Finset.univ 1 = M.competitor ∧ payoff0 K Finset.univ 2 = M.outside

def SingleFullTree (M : Market J) (K : ReducedTree (Fin 3)) : Prop :=
  (∀ ω, mass0 K ω = if ω = Finset.univ then 1 else 0) ∧
  (∀ i, payoff0 K Finset.univ i = fullVal M (mean M.product) i)

def SinglePairTree (M : Market J) (K : ReducedTree (Fin 2)) : Prop :=
  (∀ ω, mass0 K ω = if ω = Finset.univ then 1 else 0) ∧
  (∀ i, payoff0 K Finset.univ i = pairVal M (mean M.product) i)


theorem promotedMenu_ne_univ : promotedMenu ≠ Finset.univ := by decide

def supportedRows {S : Type*} [Fintype S] [DecidableEq S]
    (rows : Finset (Finset S)) (hfull : Finset.univ ∈ rows)
    (hne : ∀ ω ∈ rows, ω.Nonempty) (p : Finset S → ℝ)
    (hp : ∀ ω ∈ rows, 0 < p ω) (htotal : ∑ ω ∈ rows, p ω = 1)
    (u : Finset S → S → ℝ) : ReducedTree S where
  support := {
    menus := rows
    support_ne := ⟨_, hfull⟩
    menu_ne := hne
    covers := fun s => ⟨Finset.univ, hfull, Finset.mem_univ s⟩ }
  parameters := {
    mass := fun ω => p ω.val
    mass_pos := fun ω => hp _ ω.property
    sum_mass := by
      change ∑ ω ∈ rows.attach, p ω.val = 1
      rwa [Finset.sum_attach]
    payoff := fun i => u i.1.val i.2.val }

private theorem mass_supportedRows {S : Type*} [Fintype S] [DecidableEq S]
    (rows : Finset (Finset S)) (hfull hne p hp htotal u) (ω : Finset S) :
    mass0 (supportedRows rows hfull hne p hp htotal u) ω = if ω ∈ rows then p ω else 0 := by
  by_cases h : ω ∈ rows <;> simp [mass0, supportedRows, h]

/-- At either endpoint there is a single menu with probability one on its active type. -/
def singleTree {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (u : S → ℝ) : ReducedTree S :=
  supportedRows {Finset.univ} (by simp) (by simp)
    (fun _ => 1) (by simp) (by simp) (fun _ => u)

theorem mass_singleTree {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (u : S → ℝ)
    (ω : Finset S) : mass0 (singleTree u) ω = if ω = Finset.univ then 1 else 0 := by
  simp [singleTree, mass_supportedRows]

theorem payoff_singleTree {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (u : S → ℝ)
    (s : S) : payoff0 (singleTree u) Finset.univ s = u s :=
  payoff0_of_mem _ (by simp [singleTree, supportedRows]) (Finset.mem_univ s)

theorem singleFullTree_exists (M : Market J) : ∃ K, SingleFullTree M K :=
  ⟨singleTree _, mass_singleTree _, payoff_singleTree _⟩

theorem singlePairTree_exists (M : Market J) : ∃ K, SinglePairTree M K :=
  ⟨singleTree _, mass_singleTree _, payoff_singleTree _⟩

/-- Two distinct supported rows on H,C,O, with their actual positive masses. -/
def interiorTree (M : Market J) (τ : Rule J) (hT : 0 < frequency τ) (hT' : frequency τ < 1) :
    ReducedTree (Fin 3) :=
  supportedRows {promotedMenu, Finset.univ} (by simp)
    (by
      intro ω hω
      rcases Finset.mem_insert.mp hω with rfl | h
      · exact ⟨0, by decide⟩
      · exact Finset.mem_singleton.mp h ▸ Finset.univ_nonempty)
    (fun ω => if ω = promotedMenu then frequency τ else 1 - frequency τ)
    (fun _ _ => by split <;> first | exact hT | exact sub_pos.mpr hT')
    (by simp [promotedMenu_ne_univ, promotedMenu_ne_univ.symm])
    (fun ω => if ω = promotedMenu then ![promotedMean M τ, 0, M.outside]
      else fullVal M (competitiveMean M τ))

theorem interiorTree_spec (M : Market J) (τ : Rule J) (hT : 0 < frequency τ)
    (hT' : frequency τ < 1) : InteriorTree M τ (interiorTree M τ hT hT') := by
  have hp (s : Fin 3) (hs : s ∈ promotedMenu) :
      payoff0 (interiorTree M τ hT hT') promotedMenu s = ![promotedMean M τ, 0, M.outside] s := by
    rw [payoff0_of_mem _ (by simp [interiorTree, supportedRows]) hs]
    simp [interiorTree, supportedRows]
  have hf (s : Fin 3) : payoff0 (interiorTree M τ hT hT') Finset.univ s =
      fullVal M (competitiveMean M τ) s := by
    rw [payoff0_of_mem _ (by simp [interiorTree, supportedRows]) (Finset.mem_univ s)]
    simp [interiorTree, supportedRows, promotedMenu_ne_univ.symm]
  refine ⟨?_, hp 0 (by decide), hp 2 (by decide), hf 0, hf 1, hf 2⟩
  intro ω
  by_cases h : ω = promotedMenu <;> by_cases k : ω = Finset.univ <;>
    simp [interiorTree, mass_supportedRows, h, k, promotedMenu_ne_univ, promotedMenu_ne_univ.symm] at *

section RowSums
variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem sum_mass_rows (K : ReducedTree S) (f : Finset S → ℝ) :
    ∑ ω : Menu K.support, K.parameters.mass ω * f ω.val = ∑ ω, mass0 K ω * f ω := by
  calc
    _ = ∑ ω, if h : ω ∈ K.support.menus then K.parameters.mass ⟨ω,h⟩ * f ω else 0 :=
      Finset.sum_attach_eq_sum_dite _ _
    _ = _ := Finset.sum_congr rfl (fun ω _ => by by_cases h : ω ∈ K.support.menus <;> simp [h])

theorem propensity_rows (K : ReducedTree S) (β : Sensitivity) (z : Valuation S) (s : S) :
    propensity K β z s = ∑ ω, mass0 K ω * logit β z ω s := by
  rw [propensity, selectionMass_eq_sum_univ]
  exact sum_mass_rows K (fun ω => logit β z ω s)

theorem rewardMass_rows (K : ReducedTree S) (β : Sensitivity) (z : Valuation S) (s : S) :
    rewardMass K β z s = ∑ ω, mass0 K ω * (logit β z ω s * payoff0 K ω s) := by
  rw [rewardMass, profileRewardMass_eq_sum_univ]
  simp_rw [mul_assoc]
  exact sum_mass_rows K (fun ω => logit β z ω s * payoff0 K ω s)

theorem sum_singleRow {K : ReducedTree S}
    (hK : ∀ ω, mass0 K ω = if ω = Finset.univ then 1 else 0) (f : Finset S → ℝ) :
    ∑ ω, mass0 K ω * f ω = f Finset.univ := by
  simp_rw [hK, ite_mul, one_mul, zero_mul]
  simp

end RowSums

theorem sum_interiorRows {M : Market J} {τ : Rule J} {K : ReducedTree (Fin 3)}
    (hK : InteriorTree M τ K) (f : Finset (Fin 3) → ℝ) :
    ∑ ω, mass0 K ω * f ω = frequency τ * f promotedMenu + (1 - frequency τ) * f Finset.univ := by
  have he (ω : Finset (Fin 3)) : mass0 K ω * f ω =
      (if ω = promotedMenu then frequency τ * f ω else 0) +
      (if ω = Finset.univ then (1 - frequency τ) * f ω else 0) := by
    rw [hK.1]
    by_cases h : ω = promotedMenu
    · subst ω
      simp [promotedMenu_ne_univ]
    · by_cases k : ω = Finset.univ <;> simp [h, k, promotedMenu_ne_univ.symm]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

end CQL.Prominence
