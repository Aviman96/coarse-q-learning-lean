module

public import CQL.Prominence.DeterministicInformed
public import CQL.Prominence.DeterministicOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal deterministic prominence

Proposition G.4, Appendix G, lines 4629–4700, p. 108 and main
Proposition 5, lines 1197–1219, pp. 32–33. The primary maximizers are
characterized over all subsets, including both maximizers at equality.
-/

@[expose] public section
noncomputable section
namespace CQL.Prominence

structure ThreeOptimum (M : Market 3) : Prop where
  primary : ∀ Q, PrimaryOptimum (deterministicProfit M) Q ↔
    (Q = {0} ∧ (1-threeRate M) * M.margin 1 ≤ threeRate M * M.margin 2) ∨
    (Q = {0, 1} ∧ threeRate M * M.margin 2 ≤ (1-threeRate M) * M.margin 1)
  strict_high : StrictOptimum (deterministicProfit M) {0} ↔
    (1-threeRate M) * M.margin 1 < threeRate M * M.margin 2
  strict_pair : StrictOptimum (deterministicProfit M) {0, 1} ↔
    threeRate M * M.margin 2 < (1-threeRate M) * M.margin 1
  selected : ∀ Q, LeastProminenceOptimum (deterministicProfit M) Q ↔
    Q = if (1-threeRate M) * M.margin 1 ≤ threeRate M * M.margin 2 then {0} else {0, 1}
  value : IsGreatest (Set.range (deterministicProfit M))
    ((M.margin 0 + max (threeRate M * (M.margin 1 + M.margin 2)) (M.margin 1)) / 3)

theorem three_optimum {M : Market 3} (h : ThreeSetup M) : ThreeOptimum M := by
  let H : Finset (Fin 3) := {0}
  let HM : Finset (Fin 3) := {0, 1}
  let f := deterministicProfit M
  let L := threeRate M * M.margin 2
  let R := (1 - threeRate M) * M.margin 1
  have e := three_outcome h
  have hdiff : 3 * (f H - f HM) = L - R := by
    dsimp only [f, H, HM, L, R]
    rw [e.profit_high, e.profit_pair]
    ring
  have hne : H ≠ HM := by decide
  have hother (Q : Finset (Fin 3)) (hH : Q ≠ H) (hHM : Q ≠ HM) : f Q < f HM := by
    have cases : ∀ P : Finset (Fin 3), P ≠ {0} → P ≠ {0,1} → (P = ∅ ∨ 2 ∈ P) ∨ P = {1} := by decide
    change deterministicProfit M Q < deterministicProfit M {0,1}
    rw [e.profit_pair]
    rcases cases Q hH hHM with hzero | rfl
    · rw [e.other_profit Q hzero]
      linarith [h.margin_pos 0, h.margin_pos 1]
    · rw [e.profit_medium]
      linarith [h.margin_pos 0]
  have primary (Q : Finset (Fin 3)) :
      PrimaryOptimum f Q ↔ (Q = H ∧ R ≤ L) ∨ (Q = HM ∧ L ≤ R) := by
    constructor
    · intro hQ
      by_cases he : Q = H
      · subst Q
        exact Or.inl ⟨rfl, by linarith only [hdiff, hQ HM]⟩
      by_cases he' : Q = HM
      · subst Q
        exact Or.inr ⟨rfl, by linarith only [hdiff, hQ H]⟩
      exact False.elim ((hother Q he he').not_ge (hQ HM))
    · rintro (⟨rfl, hsel⟩ | ⟨rfl, hsel⟩) Q
      · have hle : f HM ≤ f H := by linarith only [hdiff, hsel]
        by_cases hH : Q = H
        · exact hH ▸ le_rfl
        by_cases hHM : Q = HM
        · exact hHM ▸ hle
        exact (hother Q hH hHM).le.trans hle
      · by_cases hH : Q = H
        · subst Q
          linarith only [hdiff, hsel]
        by_cases hHM : Q = HM
        · exact hHM ▸ le_rfl
        exact (hother Q hH hHM).le
  refine ⟨primary, ?_, ?_, ?_, ?_⟩
  · change StrictOptimum f H ↔ R < L
    constructor
    · intro hs
      linarith only [hdiff, hs HM hne.symm]
    · intro hsel Q hQ
      have hlt : f HM < f H := by linarith only [hdiff, hsel]
      by_cases hm : Q = HM
      · exact hm ▸ hlt
      exact (hother Q hQ hm).trans hlt
  · change StrictOptimum f HM ↔ L < R
    constructor
    · intro hs
      linarith only [hdiff, hs H hne]
    · intro hsel Q hQ
      by_cases hh : Q = H
      · subst Q
        linarith only [hdiff, hsel]
      exact hother Q hh hQ
  · intro Q
    change LeastProminenceOptimum f Q ↔ Q = if R ≤ L then H else HM
    by_cases hsel : R ≤ L
    · rw [ite_eq_left hsel]
      have hH := (primary H).2 (Or.inl ⟨rfl, hsel⟩)
      constructor
      · rintro ⟨hQ, hfreq⟩
        rcases (primary Q).1 hQ with ⟨hq, _⟩ | ⟨rfl, _⟩
        · exact hq
        · have hf := hfreq H hH
          norm_num [H, HM] at hf
      · rintro rfl
        refine ⟨hH, fun P hP => ?_⟩
        rcases (primary P).1 hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num [H, HM]
    · rw [ite_eq_right hsel]
      have unique (P : Finset (Fin 3)) : PrimaryOptimum f P ↔ P = HM := by
        rw [primary]
        simp [hsel, (lt_of_not_ge hsel).le]
      constructor
      · exact fun hQ => (unique Q).mp hQ.1
      · rintro rfl
        refine ⟨(unique HM).mpr rfl, fun P hP => ?_⟩
        rw [(unique P).mp hP]
  · by_cases hsel : R ≤ L
    · have hmax : M.margin 1 ≤ threeRate M * (M.margin 1 + M.margin 2) := by
        dsimp only [R, L] at hsel
        linarith only [hsel]
      rw [max_eq_left hmax, ← e.profit_high]
      exact ⟨⟨H, rfl⟩, fun _ ⟨P, he⟩ => he ▸ (primary H).2 (Or.inl ⟨rfl, hsel⟩) P⟩
    · have hlt := lt_of_not_ge hsel
      have hmax : threeRate M * (M.margin 1 + M.margin 2) ≤ M.margin 1 := by
        dsimp only [R, L] at hlt
        linarith only [hlt]
      rw [max_eq_right hmax, ← e.profit_pair]
      exact ⟨⟨HM, rfl⟩, fun _ ⟨P, he⟩ => he ▸ (primary HM).2 (Or.inr ⟨rfl, hlt.le⟩) P⟩

end CQL.Prominence
