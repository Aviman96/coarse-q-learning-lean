module

public import CQL.Bayesian.LogLikelihood
import Mathlib.Tactic.Ring

/-!
# Both equalities of the expected loss formula in Appendix H

The first constant is the menu divergence and the second constant
is the finite expected loss of the pooled model. All incidence sums
include zero weights with their extended-value convention.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
variable {T : ReducedTree S} (D : Model T Y)
variable {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}

def menuLaw (T : ReducedTree S) : Law (Menu T.support) :=
  ⟨T.parameters.mass, fun ω => (T.parameters.mass_pos ω).le, T.parameters.sum_mass⟩

def menuBelief : Law (Menu T.support) :=
  ⟨D.subjective.val, fun ω => (D.subjective.property.1 ω).le, D.subjective.property.2⟩

def seen (σ : ChoiceProfile T.support) : Law (Menu T.support × S) where
  mass i := T.parameters.mass i.1 * σ.val i.1 i.2
  nonneg i := mul_nonneg (T.parameters.mass_pos _).le (σ.nonneg _ _)
  total := by
    rw [Fintype.sum_prod_type]
    have hω (ω : Menu T.support) : ∑ s, σ.val ω s = 1 := by
      rw [← σ.sum_row ω]
      exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => σ.of_notMem ω hs).symm
    simp only [← Finset.mul_sum, hω, mul_one, T.parameters.sum_mass]

theorem seen_finite (h : Marginals α σ) (q : S → Law Y) :
    α.FiniteRisk D.objective (D.subjectiveLaw q) ↔
      (seen σ).FiniteRisk (fun i => D.actual i.1 i.2) (fun i => q i.2) := by
  rw [D.coverage h]
  constructor
  · rintro hc ⟨ω,s⟩ hs y hy
    exact hc s y ((D.pool_positive σ s y).mpr
      ⟨ω,(mul_pos_iff_of_pos_left (T.parameters.mass_pos ω)).mp hs, hy⟩)
  · intro hf s y hy
    obtain ⟨ω,hs,hh⟩ := (D.pool_positive σ s y).mp hy
    exact hf (ω,s) (mul_pos (T.parameters.mass_pos ω) hs) y hh

theorem single_plan (q : S → Law Y) (φ : Selector T.support)
    (h : (D.objective φ).Covered (D.subjectiveLaw q φ)) :
    (D.objective φ).divergence (D.subjectiveLaw q φ) =
      (menuLaw T).divergence D.menuBelief + ∑ ω, T.parameters.mass ω *
        (D.actual ω (φ ω).val).divergence (q (φ ω).val) := by
  unfold Law.divergence
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  let a := T.parameters.mass ω
  let b := D.subjective.val ω
  let P := D.actual ω (φ ω).val
  let Q := q (φ ω).val
  change _ = a * (Real.log a - Real.log b) + _
  rw [show a * (Real.log a - Real.log b) =
      a * (Real.log a - Real.log b) * ∑ y, P.mass y from by rw [P.total, mul_one]]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change a * P.mass y * (Real.log (a * P.mass y) - Real.log (b * Q.mass y)) =
    a * (Real.log a - Real.log b) * P.mass y + a * (P.mass y * (Real.log (P.mass y) - Real.log (Q.mass y)))
  rcases (P.nonneg y).eq_or_lt with he | hp
  · simp [← he]
  have ha : 0 < a := T.parameters.mass_pos _
  have hb : 0 < b := D.subjective.property.1 _
  have hq : 0 < Q.mass y := (D.subjective_pos q φ ω y).mp (h _ (mul_pos ha hp))
  rw [Real.log_mul ha.ne' hp.ne', Real.log_mul hb.ne' hq.ne']
  ring

theorem loss_formula (h : Marginals α σ) (q : S → Law Y) :
    α.expectedKL D.objective (D.subjectiveLaw q) =
      (menuLaw T).kl D.menuBelief +
        (seen σ).expectedKL (fun i => D.actual i.1 i.2) (fun i => q i.2) := by
  classical
  have hm : (menuLaw T).Covered D.menuBelief :=
    fun ω _ => D.subjective.property.1 ω
  by_cases hf : α.FiniteRisk D.objective (D.subjectiveLaw q)
  · have hs := (D.seen_finite h q).mp hf
    rw [Law.expectedKL, ite_eq_left hf, Law.kl, ite_eq_left hm, Law.expectedKL, ite_eq_left hs,
      ← WithTop.coe_add, WithTop.coe_eq_coe]
    let c := (menuLaw T).divergence D.menuBelief
    let d (ω : Menu T.support) (s : S) := (D.actual ω s).divergence (q s)
    calc
      _ = ∑ φ, α.mass φ * (c + ∑ ω, T.parameters.mass ω * d ω (φ ω).val) := by
        apply Finset.sum_congr rfl
        intro φ _
        rcases (α.nonneg φ).eq_or_lt with he | hp
        · simp [← he]
        rw [D.single_plan q φ (hf φ hp)]
      _ = c + ∑ ω, ∑ φ, α.mass φ * (T.parameters.mass ω * d ω (φ ω).val) := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, α.total, one_mul, Finset.sum_comm]
      _ = _ := by
        unfold Law.risk
        rw [Fintype.sum_prod_type]
        congr 1
        apply Finset.sum_congr rfl
        intro ω _
        refine (h.eval ω (fun s => T.parameters.mass ω * d ω s)).trans ?_
        apply Finset.sum_congr rfl
        intro s _
        change σ.val ω s * (T.parameters.mass ω * d ω s) = T.parameters.mass ω * σ.val ω s * d ω s
        ring
  · have hs := mt (D.seen_finite h q).mpr hf
    simp [Law.expectedKL, hf, hs]

def selectedLaw (σ : ChoiceProfile T.support) : Law S where
  mass s := selectionMass T σ s
  nonneg s := by
    rw [selectionMass_eq_sum_univ]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le (σ.nonneg ω s)
  total := by
    have hh := (seen σ).total
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hh
    simp_rw [selectionMass_eq_sum_univ]
    exact hh

theorem pooled_formula (h : Marginals α σ) (q : S → Law Y) :
    α.expectedKL D.objective (D.subjectiveLaw q) =
      ↑(α.risk D.objective (D.subjectiveLaw (D.pool σ))) +
        (selectedLaw σ).expectedKL (D.pool σ) q := by
  classical
  have eq : α.FiniteRisk D.objective (D.subjectiveLaw q) ↔
      (selectedLaw σ).FiniteRisk (D.pool σ) q := by
    rw [D.coverage h]
    exact ⟨fun h s _ => h s, fun h s => h s (D.selected σ s)⟩
  by_cases hf : α.FiniteRisk D.objective (D.subjectiveLaw q)
  · rw [Law.expectedKL, ite_eq_left hf, Law.expectedKL, ite_eq_left (eq.mp hf),
      ← WithTop.coe_add, WithTop.coe_eq_coe, add_comm]
    exact sub_eq_iff_eq_add.mp (D.decomposition h q hf)
  · simp [Law.expectedKL, hf, mt eq.mpr hf]

end CQL.Bayesian.Model
