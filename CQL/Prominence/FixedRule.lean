module

public import CQL.Prominence.Equilibrium
public import CQL.Prominence.FixedRuleLimits
public import CQL.Prominence.StateMass

/-!
# The equilibrium branch on the active classes

Proposition G.1 (finite-sensitivity SVE) and Lemma G.2 (fixed-rule
high-sensitivity limits), Appendix G, pp. 104–107. These statements
identify the realized reduced-tree SVE family with the branch whose
sales and payoffs converge.
-/

@[expose] public section
noncomputable section
namespace CQL.Prominence
variable {J : ℕ} {M : Market J} {τ : Rule J}

theorem interior_isSVE_iff_branch {K : ReducedTree (Fin 3)} (hK : InteriorTree M τ K)
    (hT : 0 < frequency τ) (hT' : frequency τ < 1) (β : Sensitivity) (z : Valuation (Fin 3)) :
    IsSVE K β z ↔ z = fullVal M (equilibriumBranch M τ β) := by
  rw [interior_isSVE_iff β hK hT hT']
  constructor
  · rintro ⟨he,h⟩
    exact he.trans (congrArg (fullVal M)
      ((existsUnique_fixed M τ β).unique h (equilibriumBranch_isBranch M τ β)))
  · rintro rfl
    exact ⟨rfl, equilibriumBranch_isBranch M τ β⟩

theorem singleFull_isSVE_iff_branch {K : ReducedTree (Fin 3)} (hK : SingleFullTree M K)
    (hT : frequency τ = 0) (β : Sensitivity) (z : Valuation (Fin 3)) :
    IsSVE K β z ↔ z = fullVal M (equilibriumBranch M τ β) := by
  rw [(equilibriumBranch_isBranch M τ).endpoint (Or.inl hT) β, IsSVE, singleFull_targets β hK]

theorem singlePair_isSVE_iff_branch {K : ReducedTree (Fin 2)} (hK : SinglePairTree M K)
    (hT : frequency τ = 1) (β : Sensitivity) (z : Valuation (Fin 2)) :
    IsSVE K β z ↔ z = pairVal M (equilibriumBranch M τ β) := by
  rw [(equilibriumBranch_isBranch M τ).endpoint (Or.inr hT) β, IsSVE, singlePair_targets β hK]

end CQL.Prominence
