module

public import CQL.ExponentialGeometry.Fibers
public import CQL.Direct.HighBranches

/-!
# Exponential geometry of the SVE graph

December 24, Main.ax (physical page 15, lines 568–574). See also B.1(i)–(ii)
and the arguments on physical pages 61–63. The differential obstruction
and the finite-or-interval projection theorem apply unconditionally.
-/

@[expose] public section
noncomputable section
namespace CQL.ExponentialGeometry
open MvPolynomial RealExp ExpTangent Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- The map and both polynomial families are chosen before the sensitivity
and valuation. The exponential equation cuts out the full graph, including
the zero fiber. The common tail has fixed labels, but its limits can agree. -/
theorem main_ax :
    (∃ (G : (S → ℝ) → Valuation S) (P Q : S → MvPolynomial S ℝ),
      (∀ z : S → ℝ, (∀ j, 0 < z j) → ∀ i, 0 < eval z (Q i) ∧
        G z i = eval z (P i) / eval z (Q i)) ∧
      ∀ (β : Sensitivity) (v : Valuation S),
        assessment T β v = G (fun i => Real.exp ((β : ℝ) * v i))) ∧
    (∃ f : Domain S → ℝ, Term f ∧ ∀ β v, f (β, v) = 0 ↔ IsSVE T β v) ∧
    (∀ β : Sensitivity, (sveSet T β).Nonempty ∧ (sveSet T β).Finite ∧
      IsTotallyDisconnected (sveSet T β)) ∧
    ∃ B : Sensitivity, IsGreatest (insert (0 : ℝ) (exceptional T)) (B : ℝ) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ (b : Fin n → ℝ → Valuation S)
        (x : Fin n → Valuation S) (q : Fin n → ChoiceProfile T.support),
        (∀ i, AnalyticOnNhd ℝ (b i) (Ioi (B : ℝ))) ∧
        (∀ β : Sensitivity, B < β → Function.Injective (fun i => b i β) ∧
          range (fun i => b i β) = sveSet T β) ∧
        (∀ i, Tendsto (fun β : Sensitivity => b i β) atTop (𝓝 (x i)) ∧
          Tendsto (fun β : Sensitivity => logitProfile T.support β (b i β)) atTop (𝓝 (q i)) ∧
          IsLSVE T (x i) ∧ IsVE T (x i) (q i)) ∧
        lsveSet T = range x ∧ (lsveSet T).Finite ∧ (lsveSet T).Nonempty ∧
        lsveSet T ⊆ veSet T := by
  refine ⟨⟨rationalMap T, numerator T, denominator T, fun _ hz i =>
    ⟨denominator_pos T hz i, rfl⟩, assessment_eq T⟩,
    ⟨equation T, equation_term T, equation_zero T⟩,
    fun β => ⟨(sveSet_nonempty_isCompact T β).1, Direct.finite_all_fibers T β,
      isTotallyDisconnected_sveSet T β⟩, ?_⟩
  obtain ⟨B, hB, n, hn, b, x, q, hs, hc, hl⟩ := Direct.high_branches T
  exact ⟨B, hB, n, hn, b, x, q, hs.1, hs.2, hc, hl⟩

end CQL.ExponentialGeometry
