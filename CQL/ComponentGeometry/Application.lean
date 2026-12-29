module

public import CQL.ComponentGeometry.Excision
public import CQL.ComponentGeometry.Regular
public import CQL.Structure.Fixed

/-!
# Degree and continuation on each equilibrium component

December 24, Extra.B.geometry, lines 2795–2906. All statements below
hold on a fixed reduced tree, independently of any genericity condition.
The exceptional levels concern hyperbolicity. They impose no restriction
on the degree computations or the essential-root conclusion.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Metric Direct Degree Ends FoldIndex Regularity Regularity.Continuation
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- The witness comes from the sum on the principal component. All
neighborhoods in valuation space are allowed, and a small isolating
ball also retains its entire degree. -/
theorem principal_persistence (β : Sensitivity) :
    ∃ p, IsSVE T β p ∧ p ∈ slices (principal T) β ∧
      equilibriumIndex T β p ≠ 0 ∧ JointEssential T β p ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Alone (Regularity.residual T β) p r ∧
        (∃ δ > 0, ∀ v ∈ sphere p r, δ ≤ ‖Regularity.residual T β v‖) ∧
        ∀ᶠ y : Point T.support in 𝓝 (T.parameters,β),
          degreeOn (tree y) y.2 (ball p r) = equilibriumIndex T β p ∧
          ∃ v ∈ ball p r, IsSVE (tree y) y.2 v := by
  have hc := principal_is_component T
  have he := component_formula hc β
  rw [ite_eq_left rfl] at he
  obtain ⟨p,hp,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have hm := (hc.finite β).mem_toFinset.mp hp
  exact ⟨p,hc.equilibrium hm,hm,hi,essential_of_index hi,joint_persistence hi⟩

/-- A component is isolated simultaneously on the entire bounded slab,
and separately compared with fixed unions of balls at each level. -/
theorem moving_domains {C : Set (ℝ × Valuation S)} (hc : Component T C) (b : Sensitivity) :
    ∃ U, Isolation T C b U ∧
      IsOpen ((Subtype.val : slab T b → ℝ × Valuation S) ⁻¹' U) ∧
      IsLocallyConstant (fun γ : Iic b => degreeOn T γ.val (slices U γ.val)) ∧
      ∀ β ≤ b, IsOpen (slices U β) ∧ Disjoint (sveSet T β) (frontier (slices U β)) ∧
        degreeOn T β (slices U β) = indexSum T (slices C) β ∧
        HasDegree (Regularity.residual T β) (slices U β) (if C = principal T then 1 else 0) ∧
        ∃ r, Windows T C U b β r ∧ ∀ᶠ γ in 𝓝[Iic b] β, Comparison T C U β γ r := by
  obtain ⟨U,h⟩ := isolate hc b
  refine ⟨U,h,h.relative_open,h.locally_constant hc,fun β hβ => ?_⟩
  obtain ⟨r,w⟩ := h.windows hc hβ
  exact ⟨h.slice_open hβ,h.avoids hβ,h.degree_eq_label hβ,h.degree hc hβ,
    r,w,w.comparison h hc hβ⟩

/-- Fixed-tree scope of the passage. The established structure theorem
includes finite fibers, both spectra off a common finite positive set,
analytic continuation at each regular root, odd locally constant regular
counts, both graph dimensions, finiteness of components and essentiality.
The additional fields address the argument on the printed domains. -/
structure Geometry : Prop where
  fixed : Structure.Fixed T
  positive : ∀ β v s, 0 < propensity T β v s ∧
    (∀ ω ∈ menusFor T.support s, 0 < conditionalWeight T β v s ω) ∧
    ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω = 1
  analytic : ∃ G : Valuation S × ℝ → Valuation S, AnalyticOnNhd ℝ G univ ∧
    ∀ v (β : Sensitivity), G (v,(β : ℝ)) = assessment T β v
  image : ∀ β v, assessment T β v ∈ intrinsicInterior ℝ (payoffBox T)
  compact : ∀ β, IsCompact (sveSet T β)
  zero : ∀ v, assessment T 0 v = assessment T 0 0 ∧
    HasFDerivAt (Regularity.residual T 0) (ContinuousLinearMap.id ℝ (Valuation S)) v
  box : IsOpen (outerBox T) ∧ Bornology.IsBounded (outerBox T) ∧ payoffBox T ⊆ outerBox T
  homotopy : ∀ β c, c ∈ payoffBox T →
    Continuous (fun z : ℝ × Valuation S => ThreeArguments.H T β c z.1 z.2) ∧
    ThreeArguments.H T β c 0 = (fun v => v - c) ∧
    ThreeArguments.H T β c 1 = Regularity.residual T β ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ v ∈ frontier (outerBox T), 1 ≤ ‖ThreeArguments.H T β c t v‖) ∧
      HasDegree (ThreeArguments.H T β c t) (outerBox T) 1 ∧
      degreeOn (pathTree T c t) β (outerBox T) = 1
  ambient : ∀ β, HasDegree (Regularity.residual T β) (outerBox T) 1 ∧
    degreeOn T β (outerBox T) = 1 ∧
    ∑ p ∈ (finite_all_fibers T β).toFinset, equilibriumIndex T β p = 1
  sign : ∀ β v, IsSVE T β v → RegularAt T β v →
    (fderiv ℝ (Regularity.residual T β) v).det ≠ 0 ∧
    equilibriumIndex T β v = if 0 < (fderiv ℝ (Regularity.residual T β) v).det then 1 else -1
  branches : ∀ β, Regular T β → Exhaustion T β
  connected : ∀ C, Component T C → IsPathConnected C
  traces : ∀ b C, Component T C → IsCompact (componentTrace T C b) ∧
    (∀ D, Component T D → C ≠ D → Disjoint (componentTrace T C b) (componentTrace T D b)) ∧
    ∃ U, Isolation T C b U ∧
      IsLocallyConstant (fun γ : Iic b => degreeOn T γ.val (slices U γ.val)) ∧
      ∀ β ≤ b, ∃ r, Windows T C U b β r ∧ ∀ᶠ γ in 𝓝[Iic b] β, Comparison T C U β γ r
  sum : ∀ C (hc : Component T C) β,
    ∑ p ∈ (hc.finite β).toFinset, equilibriumIndex T β p =
      if C = principal T then 1 else 0

theorem geometry : Geometry T where
  fixed := Structure.fixed T
  positive β v s := ⟨propensity_pos T β v s,fun ω hω =>
    (conditionalWeight_pos_iff T β v s ω).mpr (mem_menusFor.mp hω),sum_conditionalWeight T β v s⟩
  analytic := exists_analyticOnNhd_assessment_extension T
  image := assessment_mem_intrinsicInterior T
  compact := isCompact_sveSet T
  zero v := ⟨assessment_zero_eq T v,hasFDerivAt_zero_residual T v⟩
  box := ⟨outerBox_open T,outerBox_bounded T,payoff_subset T⟩
  homotopy β c hc := ⟨ThreeArguments.path_continuous T β c,(ThreeArguments.endpoints T β c).1,
    (ThreeArguments.endpoints T β c).2,fun _ => path_degree β hc⟩
  ambient := ambient T
  sign _ _ := fun hv hr => regular_index hv hr
  branches _ := fun hr => exhaustion hr
  connected _ := fun hc => component_paths hc
  traces b _ hc := by
    obtain ⟨U,h,_,hl,hb⟩ := moving_domains T hc b
    exact ⟨trace_compact hc b,fun _ hd hn => traces_disjoint hc hd hn b,
      U,h,hl,fun β hβ => (hb β hβ).2.2.2.2⟩
  sum _ hc := component_formula hc

end CQL.ComponentGeometry
