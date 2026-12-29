module

public import CQL.ProminencePaths.Experience
public import CQL.Prominence.PhysicalMarket

/-!
# The next choice of the brand in either physical menu

The updated class is shared by all the products. The outside option
remains present in a promoted encounter and in a competitive one.
-/

@[expose] public section
noncomputable section

namespace CQL.Prominence.Physical
variable {J : ℕ}

def brandChance (β : Sensitivity) (v : Valuation (Fin 3))
    (p : PhysicalMenu (Alternative J)) : ℝ :=
  logit β v (p.val.image classOf) 0

def HigherChance (β : Sensitivity) (x y : Valuation (Fin 3))
    (p : PhysicalMenu (Alternative J)) : Prop :=
  brandChance β x p ≤ brandChance β y p ∧
  (brandChance β x p < brandChance β y p ↔ 0 < β)

theorem both_menus (j : Fin J) (β : Sensitivity) {x y : Valuation (Fin 3)}
    (h : x 0 < y 0) (hr : ∀ i, i ≠ 0 → x i = y i) :
    HigherChance β x y (promoted j) ∧ HigherChance β x y (competitive j) := by
  have row (p : PhysicalMenu (Alternative J)) (h₀ : 0 ∈ p.val.image classOf)
      (h₂ : 2 ∈ p.val.image classOf) : HigherChance β x y p := by
    obtain ⟨hl,he⟩ := Experience.response β h hr (p.val.image classOf)
    exact ⟨hl,fun hh => (he.mp hh).1,fun hb => he.mpr ⟨hb,h₀,2,h₂,by decide⟩⟩
  exact ⟨row _ (by rw [promoted_image]; decide) (by rw [promoted_image]; decide),
    row _ (by rw [competitive_image]; decide) (by rw [competitive_image]; decide)⟩

/-- The state in which the experience occurred and the next product state
need not coincide. The comparison fixes the pre-update valuations, count
and selected class. -/
theorem brand_response (i j : Fin J) (β : Sensitivity) (κ : Prior (Fin 3))
    {a b : ℕ → Fin 3} {k l : ℕ} {u v : Valuation (Fin 3)} {r q : ℕ → ℝ}
    (ha : a k = classOf (.inl i)) (hb : b l = classOf (.inl i))
    (hn : visitsBefore a k 0 = visitsBefore b l 0)
    (hv : learningValuation κ u a r k = learningValuation κ v b q l) (hr : r k < q l) :
    let x := learningValuation κ u a r (k+1)
    let y := learningValuation κ v b q (l+1)
    y 0 - x 0 = (q l - r k) / (κ.val 0 + visitsBefore a k 0 + 1) ∧
    0 < y 0 - x 0 ∧ (∀ t, t ≠ 0 → x t = y t) ∧
    HigherChance β x y (promoted j) ∧ HigherChance β x y (competitive j) := by
  obtain ⟨he,hlt,hs⟩ := Experience.step (s := 0) κ ha hb hn hv hr
  exact ⟨he,sub_pos.mpr hlt,hs,both_menus j β hlt hs⟩

end CQL.Prominence.Physical
