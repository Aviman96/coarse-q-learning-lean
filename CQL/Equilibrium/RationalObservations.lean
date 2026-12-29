module

public import CQL.Equilibrium.ExceptionalCount
public import CQL.Equilibrium.FiberProjection

/-!
# Rational observations and sensitivity projections

For each observable, exclude the values it takes at any equilibrium
of any nonnegative rational sensitivity. This is a countable union of
countable images. Every other value defines a sensitivity projection
that contains no open interval.
-/

@[expose] public section
noncomputable section
namespace CQL.Tail
open RealExp ExpTangent Regularity Set Filter
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S) (f : Domain S → ℝ)

def rationalValues : Set ℝ :=
  ⋃ q : ℚ, (fun v => f (rationalSensitivity q,v)) '' sveSet T (rationalSensitivity q)

theorem rationalValues_countable : (rationalValues T f).Countable :=
  countable_iUnion fun q => (countable_sveSet T (rationalSensitivity q)).image _

def hit (c : ℝ) (x : Domain S) : ℝ := residual T x + (f x - c)^2

theorem hit_term (hf : Term f) (c : ℝ) : Term (hit T f c) := by
  have he := hf.sub (.parameter c)
  unfold hit
  simp only [sq]
  exact (residual_term T).add (he.mul he)

theorem hit_zero (c : ℝ) (β : Sensitivity) (v : Valuation S) :
    hit T f c (β,v) = 0 ↔ IsSVE T β v ∧ f (β,v) = c := by
  rw [hit,add_eq_zero_iff_of_nonneg (residual_nonneg T _) (sq_nonneg _),
    residual_zero,sq_eq_zero_iff,sub_eq_zero]

theorem hit_no_interval {c : ℝ} (hc : c ∉ rationalValues T f)
    {a b : ℝ} (hab : a < b) : ¬ Ioo a b ⊆ zeroProjection (hit T f c) := by
  intro hi
  obtain ⟨q,hq⟩ := exists_rat_btwn hab
  obtain ⟨β,he,v,hv⟩ := hi (show (q : ℝ) ∈ Ioo a b from hq)
  have heq : β = rationalSensitivity q := by
    apply Subtype.ext
    exact he.trans (max_eq_left (show 0 ≤ (q : ℝ) from he ▸ β.property)).symm
  subst β
  obtain ⟨hv',h⟩ := (hit_zero T f c _ v).mp hv
  exact hc (mem_iUnion.mpr ⟨q,v,hv',h⟩)

theorem eventual_avoidance {c : ℝ} (h : (zeroProjection (hit T f c)).Finite) :
    ∀ᶠ β : Sensitivity in atTop, ∀ v, IsSVE T β v → f (β,v) ≠ c := by
  obtain ⟨M,hM⟩ := h.bddAbove
  have ht : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually (eventually_gt_atTop M)] with β hβ v hv he
  exact hβ.not_ge (hM (show (β : ℝ) ∈ zeroProjection (hit T f c) from
    ⟨β,rfl,v,(hit_zero T f c β v).mpr ⟨hv,he⟩⟩))

end CQL.Tail
