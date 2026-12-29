module

public import CQL.Prominence.BoxExtremes
public import CQL.Prominence.FixedRuleLimits

/-! Population and coarse outcomes at either evaluation sensitivity in G.12. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Prominence

variable {J : ℕ}

abbrev Evaluation := Option Sensitivity
abbrev BranchFamily (J : ℕ) := Rule J → Sensitivity → ℝ

def ruleVector (τ : Rule J) : Fin J → ℝ := fun i => τ i
def fractionalCount (τ : Rule J) : ℕ := (fractionalCoordinates (ruleVector τ)).card
def IsFamily (M : Market J) (v : BranchFamily J) : Prop := ∀ τ, IsBranch M τ (v τ)

def coarseRates (M : Market J) (v : BranchFamily J) (τ : Rule J) : Evaluation → Rates
  | none => limitRates M τ
  | some β => ⟨v τ β, promotedRate M β (v τ β), competitiveRate M β (v τ β)⟩

def fineLimitRate (x cutoff : ℝ) : ℝ := if cutoff < x then 1 else if cutoff = x then 1/2 else 0

def fineRates (M : Market J) (i : Fin J) : Evaluation → ℝ × ℝ
  | none => (fineLimitRate (M.product i) M.outside, fineLimitRate (M.product i) M.competitor)
  | some β => (promotedRate M β (M.product i), competitiveRate M β (M.product i))

def fineSales (M : Market J) (τ : Rule J) (e : Evaluation) (i : Fin J) : ℝ :=
  sales τ (fineRates M i e).1 (fineRates M i e).2 i

def populationProfit (M : Market J) (v : BranchFamily J) (share : ℝ) (e : Evaluation) (τ : Rule J) : ℝ :=
  let r := coarseRates M v τ e
  share * profit M (sales τ r.promoted r.competitive) + (1-share) * profit M (fineSales M τ e)

structure CoarseOutcome where
  brandValuation : ℝ
  brandShare : ℝ
  competitorShare : ℝ
  outsideShare : ℝ
  welfare : ℝ

def coarseOutcome (M : Market J) (v : BranchFamily J) (τ : Rule J) (e : Evaluation) : CoarseOutcome :=
  let r := coarseRates M v τ e
  let d := sales τ r.promoted r.competitive
  let (c,o) := match e with
    | none => (limitCompetitor M τ, limitOutside M τ)
    | some β => (competitorShare M τ β r.valuation, outsideShare M τ β r.valuation)
  ⟨r.valuation, mean d, c, o, welfare M d c o⟩

/-- The normalized linear moment of policy coordinates against fixed state coefficients. -/
def weightedPolicy (a : Fin J → ℝ) : (Fin J → ℝ) →ₗ[ℝ] ℝ where
  toFun x := mean fun i => a i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, mean_add]
  map_smul' c x := by
    change mean (fun i => a i * (c * x i)) = c * mean (fun i => a i * x i)
    simpa only [mul_assoc, mul_comm c] using mean_mul_const (fun i => a i * x i) c

theorem weightedPolicy_one (τ : Rule J) : weightedPolicy 1 (ruleVector τ) = frequency τ := by
  simp [weightedPolicy, ruleVector, frequency]

theorem weightedPolicy_product (M : Market J) (τ : Rule J) :
    weightedPolicy M.product (ruleVector τ) = promotedMass M τ := by
  simp [weightedPolicy, ruleVector, promotedMass, mul_comm]

/-- An actual stationary rule optimizer for a prescribed family of moment rows.
The primary score can be optimized with a secondary linear frequency tie-break. -/
theorem sparse_moment_rule {k : ℕ} (rows : Fin k → (Fin J → ℝ) →ₗ[ℝ] ℝ)
    (c t : (Fin J → ℝ) →ₗ[ℝ] ℝ) (τ : Rule J) : ∃ z : Rule J,
    (∀ i, rows i (ruleVector z) = rows i (ruleVector τ)) ∧ fractionalCount z ≤ k ∧
    (∀ y : Rule J, (∀ i, rows i (ruleVector y) = rows i (ruleVector τ)) → c (ruleVector y) ≤ c (ruleVector z)) ∧
    ∀ y : Rule J, (∀ i, rows i (ruleVector y) = rows i (ruleVector τ)) →
      c (ruleVector y) = c (ruleVector z) → t (ruleVector y) ≤ t (ruleVector z) := by
  let A := LinearMap.pi rows
  obtain ⟨x,hx,hr,hm,ht⟩ := exists_sparse_box_max A c t (x := ruleVector τ) ⟨fun i => (τ i).2.1, fun i => (τ i).2.2⟩
  let z : Rule J := fun i => ⟨x i,hx.1.1 i,hx.1.2 i⟩
  have fiber (y : Rule J) (h : ∀ i, rows i (ruleVector y) = rows i (ruleVector τ)) :
      ruleVector y ∈ boxFiber A (A (ruleVector τ)) :=
    ⟨⟨fun i => (y i).2.1, fun i => (y i).2.2⟩, funext h⟩
  have hb : Module.finrank ℝ (LinearMap.range A) ≤ k := by
    simpa [Module.finrank_fintype_fun_eq_card] using (LinearMap.range A).finrank_le
  exact ⟨z, congrFun (show A x = A (ruleVector τ) from hx.2), hr.trans hb,
    fun y hy => hm _ (fiber y hy), fun y hy => ht _ (fiber y hy)⟩

/-- State coefficients of the actual population profit with the two coarse rates frozen. -/
def profitSlope (M : Market J) (share : ℝ) (e : Evaluation) (A B : ℝ) : (Fin J → ℝ) →ₗ[ℝ] ℝ :=
  weightedPolicy fun i => M.margin i * (share * (A-B) + (1-share) * ((fineRates M i e).1-(fineRates M i e).2))

def profitIntercept (M : Market J) (share : ℝ) (e : Evaluation) (B : ℝ) : ℝ :=
  mean fun i => M.margin i * (share * B + (1-share) * (fineRates M i e).2)

theorem profit_fixed_rates (M : Market J) (τ : Rule J) (share : ℝ) (e : Evaluation) (A B : ℝ) :
    share * profit M (sales τ A B) + (1-share) * profit M (fineSales M τ e) =
      profitSlope M share e A B (ruleVector τ) + profitIntercept M share e B := by
  change share * mean _ + (1-share) * mean _ = mean _ + mean _
  rw [mul_comm share, mul_comm (1-share), ← mean_mul_const, ← mean_mul_const, ← mean_add, ← mean_add]
  congr 1
  funext i
  simp only [ruleVector, sales, fineSales]
  ring

theorem populationProfit_affine (M : Market J) (v : BranchFamily J) (τ : Rule J) (share : ℝ) (e : Evaluation) :
    let r := coarseRates M v τ e
    populationProfit M v share e τ = profitSlope M share e r.promoted r.competitive (ruleVector τ) +
      profitIntercept M share e r.competitive := profit_fixed_rates M τ share e _ _

end CQL.Prominence
