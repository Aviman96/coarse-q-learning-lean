module

public import CQL.Equilibrium.HighSingleton

/-! The exact finite high-shift cutoff, including the competitive-menu mass and
the upper bound on the singleton share of any competitive winner (D.7)–(D.8). -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem classes_nonempty (T : ReducedTree S) : (univ : Finset S).Nonempty := by
  obtain ⟨s⟩ := T.support.nonempty_class
  exact ⟨s,mem_univ _⟩

def competitiveRows : Finset (Menu T.support) := univ.filter fun ω => 2 ≤ ω.val.card

theorem competitiveRows_nonempty (h : Assumptions T) : (competitiveRows T).Nonempty := by
  obtain ⟨s⟩ := T.support.nonempty_class
  obtain ⟨ω,hω⟩ := competitive_nonempty T h s
  exact ⟨ω,mem_filter.mpr ⟨mem_univ _,((mem_competitive T).mp hω).2⟩⟩

def maximumPayoff : ℝ := univ.sup' (classes_nonempty T) (payoffMax T)
def leastAnchor : ℝ := univ.inf' (classes_nonempty T) (anchor T)
def largestSingletonMass : ℝ := univ.sup' (classes_nonempty T) (fun s => mass0 T {s})
def leastCompetitiveMass (h : Assumptions T) : ℝ :=
  (competitiveRows T).inf' (competitiveRows_nonempty T h) T.parameters.mass

def lambdaStar (h : Assumptions T) : ℝ := largestSingletonMass T / (largestSingletonMass T + leastCompetitiveMass T h)
def tieCutoff (h : Assumptions T) : ℝ := (maximumPayoff T - leastAnchor T) / (1 - lambdaStar T h)
def cutoff (h : Assumptions T) : ℝ := max 0 (max (covarianceCutoff T h) (tieCutoff T h))

theorem cutoff_nonnegative (h : Assumptions T) : 0 ≤ cutoff T h := le_max_left _ _
theorem covarianceCutoff_le_cutoff (h : Assumptions T) : covarianceCutoff T h ≤ cutoff T h :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem tieCutoff_le_cutoff (h : Assumptions T) : tieCutoff T h ≤ cutoff T h :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem leastCompetitiveMass_pos (h : Assumptions T) : 0 < leastCompetitiveMass T h :=
  (Finset.lt_inf'_iff (competitiveRows_nonempty T h)).2 fun ω _ => T.parameters.mass_pos ω

theorem mass_le_largest (s : S) : mass0 T {s} ≤ largestSingletonMass T :=
  le_sup' (fun i => mass0 T {i}) (mem_univ s)

theorem largestSingletonMass_pos (h : Assumptions T) : 0 < largestSingletonMass T := by
  obtain ⟨s⟩ := T.support.nonempty_class
  exact ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (mass_le_largest T s)

theorem lambdaStar_lt_one (h : Assumptions T) : lambdaStar T h < 1 := by
  have hp := leastCompetitiveMass_pos T h
  exact (div_lt_one (add_pos (largestSingletonMass_pos T h) hp)).2 (lt_add_of_pos_right _ hp)

theorem cutoff_gap (h : Assumptions T) {z : ℝ} (hz : tieCutoff T h < z) :
    maximumPayoff T + lambdaStar T h*z < leastAnchor T + z := by
  have hd := sub_pos.mpr (lambdaStar_lt_one T h)
  have he := (div_lt_iff₀ hd).mp hz
  linarith

theorem payoff_le_maximum (s : S) (ω : Menu T.support) (hs : s ∈ ω.val) :
    payoff0 T ω.val s ≤ maximumPayoff T :=
  (le_payoffMax T s (mem_menusFor.mpr hs)).trans (le_sup' (payoffMax T) (mem_univ s))

theorem leastAnchor_le (s : S) : leastAnchor T ≤ anchor T s := inf'_le _ (mem_univ s)

theorem leastCompetitiveMass_le (h : Assumptions T) (ω : Menu T.support) (hω : 2 ≤ ω.val.card) :
    leastCompetitiveMass T h ≤ T.parameters.mass ω :=
  inf'_le (s := competitiveRows T) T.parameters.mass (mem_filter.mpr ⟨mem_univ ω,hω⟩)

theorem fraction_le_lambdaStar (h : Assumptions T) (s : S) {D : ℝ}
    (hd : mass0 T {s} + leastCompetitiveMass T h ≤ D) : mass0 T {s}/D ≤ lambdaStar T h := by
  let q := mass0 T {s}
  let p := leastCompetitiveMass T h
  let m := largestSingletonMass T
  have hq : 0 < q := (mass0_pos_iff T _).2 (h.singleton s)
  have hp : 0 < p := leastCompetitiveMass_pos T h
  have hm : 0 < m := largestSingletonMass_pos T h
  have hqm : q ≤ m := mass_le_largest T s
  change q/D ≤ m/(m+p)
  have hD : 0 < D := (add_pos hq hp).trans_le hd
  apply (div_le_div_iff₀ hD (add_pos hm hp)).2
  calc
    q*(m+p) ≤ m*(q+p) := by linarith only [mul_le_mul_of_nonneg_right hqm hp.le]
    _ ≤ m*D := mul_le_mul_of_nonneg_left hd hm.le

/-- Subtracting the common shift before adding it recovers precisely the
original model, including its whole positive-support menu law. -/
theorem undo (z : ℝ) : shift (shift T (-z)) z = T := by
  cases T with
  | mk H θ =>
    cases θ with
    | mk m hm hm1 p =>
      simp only [shift, singletonShift, ReducedTree.mk.injEq, Parameters.mk.injEq, true_and, heq_eq_eq]
      funext i
      by_cases hi : i.1.val = {i.2.val} <;> simp [hi]

end CQL.HighSingleton
