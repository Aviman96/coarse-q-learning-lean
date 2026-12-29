module

public import CQL.Ends.Shape
public import CQL.Ends.Components
public import CQL.FoldIndex.Tests

/-!
# Generic component ends and the principal-component assertion

December 24, lines 559–564, 2784–2790 and 3154–3167. Joint essentiality
somewhere on the principal component at each finite sensitivity holds for
every tree. The sign and limit assertions, together with the criterion for
essentiality at every equilibrium, hold on a single generic set in each
regime. The fixed-mass assertion uses its own full-measure residual set.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Direct Degree Folds Regularity ExpTangent Tail Critical MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {H : MenuSupport S}

theorem unique_principal_limit (ht : Tails T) :
    ∃! z : Valuation S × ChoiceProfile T.support, PrincipalLimit T z.1 z.2 := by
  obtain ⟨B,n,_,b,a,p,hc⟩ := ht
  obtain ⟨i,hi,_⟩ := hc.principal
  refine ⟨(a i,p i),hi.limit,fun z hz => ?_⟩
  obtain ⟨hx,hq⟩ := hi.unique hz
  exact Prod.ext hx hq

/-- All conclusions hold simultaneously. Only separation of the minimum
levels uses the connectivity qualification. -/
structure GenericEnds (T : ReducedTree S) : Prop where
  tests : FoldIndex.Tests T
  classification : Tails T
  geometry : Shape T
  unique_limit : ∃! z : Valuation S × ChoiceProfile T.support, PrincipalLimit T z.1 z.2
  minima : ∀ U, Component T U → U ≠ principal T → ∃ β v, MinimumFold T U β v
  separation : HighSingleton.Connected T →
    ∀ U V, Component T U → Component T V → U ≠ V →
      ∀ β γ v w, MinimumFold T U β v → MinimumFold T V γ w → β ≠ γ

theorem generic_ends (h : GenericGraph T) : GenericEnds T :=
  ⟨FoldIndex.tests h,tails h.1,shape h.1,unique_principal_limit (tails h.1),
    fun _ hu => hu.minimum_fold h.1,
    fun hc _ _ hu hv hne _ _ _ _ => MinimumFold.separate h hc hu hv hne⟩

theorem fixed_ends (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, GenericEnds ⟨H,table m π⟩ := by
  obtain ⟨U,hu,hv,ht⟩ := fixed_graph m
  exact ⟨U,hu,hv,fun π hπ => generic_ends (ht π hπ)⟩

theorem joint_ends (H : MenuSupport S) :
    Generically (fun p : Parameters H => GenericEnds ⟨H,p⟩) := by
  obtain ⟨U,hu,hv,ht⟩ := joint_graph H
  exact ⟨U,hu,hv,fun p hp => generic_ends (ht p hp)⟩

/-- Main text, lines 562–564. A direct projection retaining the cutoff
and the actual index on the single high branch. -/
theorem GenericEnds.principal (h : GenericEnds T) :
    (∃ (B : Sensitivity) (f : ℝ → Valuation S) (x : Valuation S) (q : ChoiceProfile T.support),
      IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ) ∧ PrincipalTail T B f x q) ∧
    (∃! z : Valuation S × ChoiceProfile T.support, PrincipalLimit T z.1 z.2) ∧
    (∀ β v, IsSVE T β v → (FoldIndex.JointEssential T β v ↔ RegularAt T β v)) := by
  obtain ⟨B,n,_,b,a,p,hc⟩ := h.classification
  obtain ⟨i,hi,_⟩ := hc.principal
  exact ⟨⟨B,b i,a i,p i,hc.last,hi⟩,h.unique_limit,
    fun β v hv => (h.tests.criteria β v hv).2.2.2.2⟩

/-- The first two conjuncts are unconditional. Perturbed equilibria need
not belong to any prescribed component. -/
theorem main_principal (T : ReducedTree S) :
    (∃! v, IsSVE T 0 v) ∧
    (∀ β, ∃ v, IsSVE T β v ∧ v ∈ slices (principal T) β ∧
      equilibriumIndex T β v ≠ 0 ∧ FoldIndex.JointEssential T β v) ∧
    (∀ m : PositiveSimplex (Menu T.support),
      ∃ U ∈ _root_.residual (Incidence T.support → ℝ), volume Uᶜ = 0 ∧
        ∀ π ∈ U, GenericEnds ⟨T.support,table m π⟩) ∧
    Generically (fun p : Parameters T.support => GenericEnds ⟨T.support,p⟩) :=
  ⟨existsUnique_isSVE_zero T,principal_essential T,fun m => fixed_ends m,joint_ends T.support⟩

end CQL.Ends
