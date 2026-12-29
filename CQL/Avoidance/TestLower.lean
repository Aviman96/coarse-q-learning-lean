module

public import CQL.Avoidance.StoppedMoment
import Mathlib.Tactic.Linarith

/-!
# Surviving mass and the lower bound for each tested innovation
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {A : ℕ → Set Ω} {C B b : ℝ} {w : ℕ → ℂ} {E : Set Ω} {t K : ℝ} {N : ℕ}

theorem Test.keep_large (h : Test P F X Y A C B b) (hE : MeasurableSet[F 0] E)
    (ht : 0 < t) (hK : 0 < K) (hk : 4*B^2 ≤ K^2)
    (hw : ∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2)
    {k : ℕ} (hn : k < N) (ha : P.real (E ∩ (A k)ᶜ) ≤ P.real E / 4) :
    P.real E / 2 ≤ P.real (E ∩ keep A (weight w Y) N (K*t) k) := by
  let S := keep A (weight w Y) N (K*t) k
  let R := {ω | K*t < ‖stopped A (weight w Y) N (K*t) k ω‖}
  have he : E ⊆ (E ∩ S) ∪ ((E ∩ (A k)ᶜ) ∪ (E ∩ R)) := by
    intro ω hω
    by_cases h₁ : ω ∈ A k
    · by_cases h₂ : ‖stopped A (weight w Y) N (K*t) k ω‖ ≤ K*t
      · exact Or.inl ⟨hω,hn,h₁,h₂⟩
      exact Or.inr (Or.inr ⟨hω,lt_of_not_ge h₂⟩)
    exact Or.inr (Or.inl ⟨hω,h₁⟩)
  have hc : P.real (E ∩ R) ≤ P.real E / 4 := h.cut_rare hE ht hK hk hw N k
  have hu := (measureReal_mono (μ := P) he).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add ha hc))))
  change P.real E / 2 ≤ P.real (E ∩ S)
  linarith only [hu]

theorem Test.cross_step (h : Test P F X Y A C B b) (hE : MeasurableSet[F 0] E)
    (hb : 0 < b) (ht : 0 < t) (hK : 0 < K) (hk : 4*B^2 ≤ K^2)
    (hw : ∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2)
    {k : ℕ} (hn : k < N) (ha : P.real (E ∩ (A k)ᶜ) ≤ P.real E / 4) :
    ‖w k‖^2 * (b * (P.real E / 2)) ≤
      ∫ ω in E, ⟪weight w X k ω,CQL.Avoidance.proxy A (weight w Y) N (K*t) k ω⟫ ∂P := by
  have hm := (h.proxy.weighted w).keep_known h.known N (K*t) k
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.keep_large hE ht hK hk hw hn ha) hb.le) (sq_nonneg _))
    (h.cross w hE hm (fun _ hx => hx.2.1))

omit mΩ in
theorem stopped_end (A : ℕ → Set Ω) (Y : ℕ → Ω → ℂ) (q : ℝ) {n : ℕ} (hn : N ≤ n) :
    accumulate (proxy A Y N q) n = accumulate (proxy A Y N q) N := by
  rw [← stopped_eq,← stopped_eq]
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    funext ω
    rw [stopped]
    simp only [not_lt.mpr hk,false_and,ite_false,add_zero]
    exact congrFun ih ω

end CQL.Avoidance
