module

public import CQL.DistinctFolds.Coincidences
public import CQL.DistinctFolds.Definability
public import CQL.DistinctFolds.Orientation
public import CQL.DistinctFolds.Rescaling

/-!
# Distinct critical levels and multiplicities

December 24, physical pages 64–65, lines 3083–3121. Both generic
statements concern one set of parameters, simultaneously at all
finite sensitivities. In a disconnected tree, distinct repetitions
of the very same block fold have the same sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Regularity MeasureTheory
open Filter
open scoped Matrix Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

/-- A one-menu component contributes exactly one regular solution at
every sensitivity, regardless of ties among entries of its payoff table. -/
theorem one_menu (hm : Fintype.card (Menu T.support) = 1) (β : Sensitivity) :
    Regular T β ∧ (sveSet T β).ncard = 1 := by
  obtain ⟨v,hv⟩ := (sveSet_nonempty_isCompact T β).1
  obtain ⟨ω,hω⟩ := Fintype.card_eq_one_iff.mp hm
  have ha (i : S) : ¬Active T.support i := by
    rintro ⟨τ,σ,_,_,hne⟩
    exact hne ((hω τ).trans (hω σ).symm)
  refine ⟨fun w _ => single_menu_regular hm β w,?_⟩
  have he : sveSet T β = {v} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hv)
    intro w hw
    refine Eq.trans (show w = assessment T β w from hw)
      (Eq.trans ?_ (show v = assessment T β v from hv).symm)
    rw [← evaluate_at,← evaluate_at]
    exact funext fun i => constant_assessment (ha i) _ _
  rw [he,Set.ncard_singleton]

theorem isolated [Subsingleton S] (T : ReducedTree S) (β : Sensitivity) :
    Regular T β ∧ (sveSet T β).ncard = 1 := by
  apply one_menu
  obtain ⟨ω⟩ := T.support.nonempty_menu
  refine Fintype.card_eq_one_iff.mpr ⟨ω,fun τ => Subtype.ext ?_⟩
  have h (ν : Menu T.support) (i : S) : i ∈ ν.val := by
    obtain ⟨j,hj⟩ := T.support.menu_ne _ ν.property
    exact Subsingleton.elim j i ▸ hj
  ext i
  exact iff_of_true (h τ i) (h ω i)

/-- The analytic fold, the incidence gradient for every choice of
nonzero left nullvector, and the normalization recovered row by row. -/
def Response (Q : Coordinates H E) (q : E) (p : Parameters H)
    (β : Sensitivity) (v : Valuation S) : Prop :=
  Q.read q = data p ∧ ∃ f, Branch Q q (v,(β:ℝ)) f ∧
    ∀ ℓ, LeftNull ⟨H,p⟩ β v ℓ → ℓ ≠ 0 →
      (ℓ ⬝ᵥ column ⟨H,p⟩ β v) ≠ 0 ∧
      (∀ e : Incidence H, payoffGradient Q f q e =
        ℓ e.2.val * conditionalWeight ⟨H,p⟩ β v e.2.val e.1 / (ℓ ⬝ᵥ column ⟨H,p⟩ β v)) ∧
      ∀ i, rowSum (payoffGradient Q f q) i = ℓ i / (ℓ ⬝ᵥ column ⟨H,p⟩ β v)

theorem response [CompleteSpace E] {Q : Coordinates H E} {q : E} {p : Parameters H}
    (hq : Q.read q = data p) (hv : IsSVE ⟨H,p⟩ β v) (hs : ¬ RegularAt ⟨H,p⟩ β v)
    (hj : simple ⟨H,p⟩ β v) : Response Q q p β v := by
  obtain ⟨f,h⟩ := branch_exists hq hv hs hj
  exact ⟨hq,f,h,fun _ hl hn => ⟨hl.nonzero hj hn,h.gradient hq hl hn,h.row_sum hq hl hn⟩⟩

/-- At each singular state, in particular on a normalized component. -/
structure FoldData (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop where
  positive : 0 < (β:ℝ)
  simple : DistinctFolds.simple T β v
  principal : Cofactors T β v
  left : ∃ ℓ, LeftNull T β v ℓ ∧ ℓ ≠ 0
  active : ∀ ℓ, LeftNull T β v ℓ → ℓ ≠ 0 → ∀ i, Active T.support i → ℓ i ≠ 0
  fixed : Response (payoffCoordinates (masses T)) T.parameters.payoff T.parameters β v
  joint : ∀ base : Menu T.support, Response (jointCoordinates base)
    (parameterCoordinates base T.parameters) T.parameters β v

theorem Tests.fold_data (h : Tests T) (hc : GraphConnected T.support)
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) : FoldData T β v := by
  have hj := h.simple hv hs
  have hd := cofactors h.minors hc hv hs
  exact ⟨singular_pos hv hs,hj,hd,hd.left_exists hs,fun _ hl hn => hd.active_ne hj hs hl hn,
    response rfl hv hs hj,fun base => response (read_joint base T.parameters) hv hs hj⟩

structure ConnectedFolds (T : ReducedTree S) : Prop where
  graph : MorseGraph T
  levels : DistinctLevels T
  data : ∀ β v, IsSVE T β v → ¬ RegularAt T β v → FoldData T β v

theorem Tests.connected (h : Tests T) (hc : GraphConnected T.support) : ConnectedFolds T :=
  ⟨h.good.morse,h.levels hc,fun _ _ => h.fold_data hc⟩

/-- All conclusions at one critical level, including the sign in each
repeated local chart. The product defining the multiplier omits only
the singular block. -/
def CriticalCount (T : ReducedTree S) (β : Sensitivity) : Prop :=
  0 < (β:ℝ) ∧ ∃ (j : Block T.support) (z : Valuation (Nodes j)),
    UniqueCritical T β j z ∧
    (∀ v, v ∈ singularFiber T β ↔ IsSVE T β v ∧ restrict T.support v j = z) ∧
    (singularFiber T β).ncard = repetitions T β j ∧
    (GraphConnected T.support → repetitions T β j = 1) ∧
    (∀ v ∈ singularFiber T β, PairAt T β v ∧
      0 < foldJacobian (equation T) (v,(β:ℝ)) *
        foldJacobian (equation (tree T j)) (z,(β:ℝ))) ∧ Jump T β j z

theorem AllTests.count (h : AllTests T) (hs : ¬ Regular T β) : CriticalCount T β := by
  obtain ⟨hb,j,z,hc,hn,hp,hj⟩ := h.at_level hs
  exact ⟨hb,j,z,hc,hc.iff,hn,fun hu => repetitions_connected hu β j,
    fun v hv => ⟨hp v hv,hc.same_side h hv⟩,hj⟩

/-- A common window for the two counts, with the same signed jump
and midpoint as in the one-sided filter formulation. -/
theorem Jump.common {j : Block T.support} {z : Valuation (Nodes j)}
    (h : Jump T β j z) :
    let M := repetitions T β j
    let J := foldJacobian (equation (tree T j)) (z,(β:ℝ))
    ∃ left right : ℕ,
      (∀ᶠ γ in 𝓝 β, (γ < β → (sveSet T γ).ncard = left) ∧
        (β < γ → (sveSet T γ).ncard = right)) ∧
      left + right = 2 * (sveSet T β).ncard ∧ Nat.dist left right = 2*M ∧
      ((0 < J ∧ right = left + 2*M) ∨ (J < 0 ∧ left = right + 2*M)) := by
  obtain ⟨_,_,left,right,hl,hr,he⟩ := h
  exact ⟨left,right,(eventually_nhdsWithin_iff.mp hl).and (eventually_nhdsWithin_iff.mp hr),he⟩

structure Conclusion (T : ReducedTree S) : Prop where
  graph : MorseGraph T
  connected : GraphConnected T.support → ConnectedFolds T
  blocks : ∀ i, ConnectedFolds (tree T i)
  separate : ∀ β i j, ¬ Regular (tree T i) β → ¬ Regular (tree T j) β → i = j
  count : ∀ β, ¬ Regular T β → CriticalCount T β

theorem AllTests.conclusion (h : AllTests T) : Conclusion T :=
  ⟨h.good.morse,h.toTests.connected,fun i => (h.components i).connected (connected_local _ _),
    fun _ _ _ => h.separate,fun _ => h.count⟩

theorem fixed_distinct (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, Conclusion ⟨H,table m π⟩ := by
  obtain ⟨U,hu,hv,ht⟩ := fixed_tests m
  exact ⟨U,hu,hv,fun π hπ => (ht π hπ).conclusion⟩

theorem joint_distinct (H : MenuSupport S) :
    Generically (fun p : Parameters H => Conclusion ⟨H,p⟩) := by
  obtain ⟨U,hu,hv,ht⟩ := joint_tests H
  exact ⟨U,hu,hv,fun p hp => (ht p hp).conclusion⟩

end CQL.DistinctFolds
