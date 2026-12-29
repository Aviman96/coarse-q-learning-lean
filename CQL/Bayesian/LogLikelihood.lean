module

public import CQL.Bayesian.PooledModel
public import CQL.Bayesian.Information
import Mathlib.Tactic.Ring

/-!
# Objective and subjective plan laws and their KL minimizer

Appendix H, lines 9132–9177 and 9270–9306. The objective law of every
plan may have its own support. The finite constant in the decomposition
is the expected loss at the pooled law.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian

variable {W S Y : Type*} [Fintype W] [Fintype S] [DecidableEq S] [Fintype Y]

def outcome (p : PositiveSimplex W) (R : W → Law Y) : Law (W × Y) where
  mass i := p.val i.1 * (R i.1).mass i.2
  nonneg i := mul_nonneg (p.property.1 _).le ((R i.1).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one, p.property.2]

namespace Model
variable {T : ReducedTree S} (D : Model T Y)

def objective (φ : Selector T.support) : Law (Menu T.support × Y) :=
  outcome ⟨T.parameters.mass, T.parameters.mass_pos, T.parameters.sum_mass⟩
    (fun ω => D.actual ω (φ ω).val)

def subjectiveLaw (q : S → Law Y) (φ : Selector T.support) : Law (Menu T.support × Y) :=
  outcome D.subjective (fun ω => q (φ ω).val)

theorem objective_pos (φ : Selector T.support) (ω : Menu T.support) (y : Y) :
    0 < (D.objective φ).mass (ω,y) ↔ 0 < (D.actual ω (φ ω).val).mass y :=
  mul_pos_iff_of_pos_left (T.parameters.mass_pos ω)

theorem subjective_pos (q : S → Law Y) (φ : Selector T.support) (ω : Menu T.support) (y : Y) :
    0 < (D.subjectiveLaw q φ).mass (ω,y) ↔ 0 < (q (φ ω).val).mass y :=
  mul_pos_iff_of_pos_left (D.subjective.property.1 ω)

theorem identified (φ : Selector T.support) {p q : S → Law Y}
    (h : D.subjectiveLaw p φ = D.subjectiveLaw q φ) : p = q := by
  funext s
  apply Law.ext
  intro y
  let ω : Menu T.support := ⟨{s},D.singleton s⟩
  have he : (φ ω).val = s := Finset.mem_singleton.mp (φ ω).property
  have hc := congrArg (fun r : Law (Menu T.support × Y) => r.mass (ω,y)) h
  change D.subjective.val ω * (p (φ ω).val).mass y =
    D.subjective.val ω * (q (φ ω).val).mass y at hc
  rw [he] at hc
  exact mul_left_cancel₀ (D.subjective.property.1 ω).ne' hc

variable {σ : ChoiceProfile T.support} {α : Law (Selector T.support)}

theorem coverage (h : Marginals α σ) (q : S → Law Y) :
    α.FiniteRisk D.objective (D.subjectiveLaw q) ↔
      ∀ s, (D.pool σ s).Covered (q s) := by
  constructor
  · intro hf s y hy
    obtain ⟨ω, hσ, ha⟩ := (D.pool_positive σ s y).mp hy
    obtain ⟨φ,hφ,rfl⟩ := (h.positive _ _).mp hσ
    exact (D.subjective_pos q φ ω y).mp (hf φ hφ _ ((D.objective_pos φ ω y).mpr ha))
  · rintro hc φ hφ ⟨ω,y⟩ hy
    exact (D.subjective_pos q φ ω y).mpr (hc _ _
      ((D.pool_positive _ _ _).mpr ⟨ω, (h.positive _ _).mpr ⟨φ,hφ,rfl⟩,
        (D.objective_pos φ ω y).mp hy⟩))

theorem pooled_risk_finite (h : Marginals α σ) :
    α.FiniteRisk D.objective (D.subjectiveLaw (D.pool σ)) :=
  (D.coverage h _).mpr fun _ _ hp => hp

theorem expectation (h : Marginals α σ) (f : S → Y → ℝ) :
    (∑ φ, α.mass φ * ∑ i : Menu T.support × Y,
      (D.objective φ).mass i * f (φ i.1).val i.2) =
    ∑ s, selectionMass T σ s * ∑ y, (D.pool σ s).mass y * f s y := by
  calc
    _ = ∑ ω, ∑ φ, α.mass φ * (∑ y, T.parameters.mass ω *
        (D.actual ω (φ ω).val).mass y * f (φ ω).val y) := by
      simp only [Fintype.sum_prod_type, objective, outcome]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ ω, ∑ s, σ.val ω s *
        (∑ y, T.parameters.mass ω * (D.actual ω s).mass y * f s y) :=
      Finset.sum_congr rfl fun ω _ =>
        h.eval ω (fun s => ∑ y, T.parameters.mass ω * (D.actual ω s).mass y * f s y)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, pool_mass, joint, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := Y))]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring

theorem decomposition (h : Marginals α σ) (q : S → Law Y)
    (hf : α.FiniteRisk D.objective (D.subjectiveLaw q)) :
    α.risk D.objective (D.subjectiveLaw q) - α.risk D.objective (D.subjectiveLaw (D.pool σ)) =
      ∑ s, selectionMass T σ s * (D.pool σ s).divergence (q s) := by
  let f (s : S) (y : Y) := Real.log ((D.pool σ s).mass y) - Real.log ((q s).mass y)
  refine Eq.trans ?_ (D.expectation h f)
  unfold Law.risk
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro φ _
  rcases (α.nonneg φ).eq_or_lt with hz | hp
  · simp [← hz]
  rw [← mul_sub]
  congr 1
  unfold Law.divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨ω,y⟩ _
  rcases ((D.objective φ).nonneg (ω,y)).eq_or_lt with hz | hi
  · simp [← hz]
  have hq := (D.subjective_pos q φ ω y).mp (hf φ hp _ hi)
  have hc := (D.subjective_pos (D.pool σ) φ ω y).mp (D.pooled_risk_finite h φ hp _ hi)
  have hw := (D.subjective.property.1 ω).ne'
  simp only [subjectiveLaw, outcome, f, Real.log_mul hw hq.ne', Real.log_mul hw hc.ne']
  ring

theorem strict_minimum (h : Marginals α σ) (q : S → Law Y) (hne : q ≠ D.pool σ) :
    α.expectedKL D.objective (D.subjectiveLaw (D.pool σ)) <
      α.expectedKL D.objective (D.subjectiveLaw q) := by
  classical
  rw [Law.expectedKL, ite_eq_left (D.pooled_risk_finite h), Law.expectedKL]
  split
  next hf =>
    apply WithTop.coe_lt_coe.mpr
    apply sub_pos.mp
    rw [D.decomposition h q hf]
    have hc := (D.coverage h q).mp hf
    obtain ⟨s,hs⟩ : ∃ s, D.pool σ s ≠ q s := by
      by_contra! h
      exact hne (funext h).symm
    exact Finset.sum_pos'
      (fun r _ => mul_nonneg (D.selected σ r).le
        (Law.divergence_nonneg _ _ (hc r)))
      ⟨s, Finset.mem_univ _, mul_pos (D.selected σ s)
        (Law.divergence_pos _ _ (hc s) hs)⟩
  next => exact WithTop.coe_lt_top _

def Minimizer (α : Law (Selector T.support)) (q : S → Law Y) : Prop :=
  ∀ r, α.expectedKL D.objective (D.subjectiveLaw q) ≤ α.expectedKL D.objective (D.subjectiveLaw r)

theorem minimizer (h : Marginals α σ) (q : S → Law Y) :
    D.Minimizer α q ↔ q = D.pool σ := by
  constructor
  · intro hm
    by_contra hn
    exact (D.strict_minimum h q hn).not_ge (hm _)
  · rintro rfl r
    by_cases hr : r = D.pool σ
    · rw [hr]
    · exact (D.strict_minimum h r hr).le

end Model
end CQL.Bayesian
