module

public import CQL.ComponentGeometry.Windows
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Excision and normalization on the moving slices

December 24, lines 2888–2900 and (B.4). The fixed union of balls has
the same zeros as each nearby moving slice. Additivity and joint
stability on the individual balls give local constancy before the
degree on a component is evaluated.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Metric Direct Degree Ends
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {C U : Set (ℝ × Valuation S)} {b β : Sensitivity}
  {r : Valuation S → ℝ}

theorem Isolation.sum (h : Isolation T C b U) (hc : Component T C) (hβ : β ≤ b) :
    degreeOn T β (slices U β) =
      ∑ p ∈ (hc.finite β).toFinset, equilibriumIndex T β p := by
  rw [h.degree_eq_label hβ,indexSum,← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter,Set.Finite.mem_toFinset]
  exact ⟨fun hp => hp.2,fun hp => ⟨hc.equilibrium hp,hp⟩⟩

theorem Windows.add (w : Windows T C U b β r) (hc : Component T C) (γ : Sensitivity) :
    degreeOn T γ (balls C β r) =
      ∑ p ∈ (hc.finite β).toFinset, degreeOn T γ (ball p (r p)) := by
  have he : balls C β r = ⋃ p ∈ (hc.finite β).toFinset, ball p (r p) := by
    ext x
    simp [balls]
  rw [he]
  refine additivity T γ _ _ fun p hp q hq hn => ?_
  exact (w.separate ((hc.finite β).mem_toFinset.mp hp)
    ((hc.finite β).mem_toFinset.mp hq) hn).mono ball_subset_closedBall ball_subset_closedBall

/-- All fixed-ball and moving-slice conclusions hold on the same
parameter neighborhood. The set of centers is the fiber at β. -/
structure Comparison (T : ReducedTree S) (C U : Set (ℝ × Valuation S))
    (β γ : Sensitivity) (r : Valuation S → ℝ) : Prop where
  inside : closure (balls C β r) ⊆ slices U γ
  roots : sveSet T γ ∩ slices U γ = sveSet T γ ∩ balls C β r
  excise : degreeOn T γ (slices U γ) = degreeOn T γ (balls C β r)
  individual : ∀ p ∈ slices C β, degreeOn T γ (ball p (r p)) = equilibriumIndex T β p
  fixed : degreeOn T γ (balls C β r) = degreeOn T β (slices U β)
  correct : HasDegree (Regularity.residual T γ) (balls C β r) (degreeOn T β (slices U β))

theorem Windows.comparison (w : Windows T C U b β r) (h : Isolation T C b U)
    (hc : Component T C) (hβ : β ≤ b) :
    ∀ᶠ γ in 𝓝[Iic b] β, Comparison T C U β γ r := by
  have hs : ∀ᶠ γ in 𝓝 β, ∀ p ∈ slices C β,
      degreeOn T γ (ball p (r p)) = equilibriumIndex T β p :=
    (eventually_all_finite (hc.finite β)).mpr fun p hp =>
      ball_degree (w.positive p hp) (w.isolated p hp)
  filter_upwards [self_mem_nhdsWithin,w.closure_inside hc,w.cover,
    hs.filter_mono nhdsWithin_le_nhds] with γ hγ hi hcov hind
  have he (v) (hv : IsSVE T γ v) : v ∈ slices U γ ↔ v ∈ balls C β r :=
    ⟨fun hv' => hcov ((h.owns hγ hv).mp hv'),fun hv' => hi (subset_closure hv')⟩
  have hf : Disjoint (sveSet T γ) (frontier (balls C β r)) := by
    refine disjoint_left.mpr fun p hp hz => hz.2 ?_
    have ho : IsOpen (balls C β r) := isOpen_biUnion (fun _ _ => isOpen_ball)
    rw [ho.interior_eq]
    exact (he p hp).mp (hi hz.1)
  have heq : degreeOn T γ (balls C β r) = degreeOn T β (slices U β) := by
    rw [w.add hc γ,h.sum hc hβ]
    exact Finset.sum_congr rfl fun p hp => hind p ((hc.finite β).mem_toFinset.mp hp)
  refine ⟨hi,?_,excision T γ he,hind,heq,heq ▸ degreeOn_correct T γ hf⟩
  ext v
  exact and_congr_right (he v)

theorem Isolation.locally_constant (h : Isolation T C b U) (hc : Component T C) :
    IsLocallyConstant (fun γ : Iic b => degreeOn T γ.val (slices U γ.val)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
  obtain ⟨r,w⟩ := h.windows hc t.property
  refine (eventually_nhds_subtype_iff (Iic b) t
    (fun γ => degreeOn T γ (slices U γ) = degreeOn T t.val (slices U t.val))).mpr ?_
  filter_upwards [w.comparison h hc t.property] with γ hγ
  exact hγ.excise.trans hγ.fixed

theorem Isolation.constant (h : Isolation T C b U) (hc : Component T C) (hβ : β ≤ b)
    {γ : Sensitivity} (hγ : γ ≤ b) :
    degreeOn T γ (slices U γ) = degreeOn T β (slices U β) := by
  let : PreconnectedSpace (Iic b) := Subtype.preconnectedSpace isPreconnected_Iic
  exact (h.locally_constant hc).apply_eq_of_preconnectedSpace ⟨γ,hγ⟩ ⟨β,hβ⟩

/-- The unique zero-sensitivity root lies in the moving domain exactly
for the principal component. Its residual has index +1. -/
theorem Isolation.normalization (h : Isolation T C b U) (hc : Component T C) :
    degreeOn T 0 (slices U 0) = if C = principal T then 1 else 0 := by
  have h0 : (0,assessment T 0 0) ∈ C ↔ C = principal T := by
    constructor
    · exact fun hp => hc.at_point hp
    · rintro rfl
      exact mem_connectedComponentIn (origin_mem T)
  have he : (finite_all_fibers T 0).toFinset = {assessment T 0 0} := by
    ext p
    simp [sveSet_zero]
  rw [h.degree_eq_label (show 0 ≤ b from bot_le),indexSum,he,Finset.sum_singleton,index_zero]
  simp [slices,h0]

theorem Isolation.degree (h : Isolation T C b U) (hc : Component T C) (hβ : β ≤ b) :
    HasDegree (Regularity.residual T β) (slices U β) (if C = principal T then 1 else 0) := by
  have hd := degreeOn_correct T β (h.avoids hβ)
  rwa [h.constant hc (show 0 ≤ b from bot_le) hβ,h.normalization hc] at hd

/-- Equation (B.4), obtained by taking the parameter of interest as the
right endpoint of the slab. The sum is over the actual component fiber. -/
theorem component_formula (hc : Component T C) (β : Sensitivity) :
    ∑ p ∈ (hc.finite β).toFinset, equilibriumIndex T β p =
      if C = principal T then 1 else 0 := by
  obtain ⟨U,h⟩ := isolate hc β
  rw [← h.sum hc le_rfl,h.constant hc (show 0 ≤ β from bot_le) le_rfl,h.normalization hc]

end CQL.ComponentGeometry
