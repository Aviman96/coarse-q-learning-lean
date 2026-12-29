module

public import CQL.Math.LocateRecurrent
public import CQL.Math.IsolationNeighborhood

/-!
# Disjoint neighborhoods with uniform isolation

December C.2. The neighborhoods are common to the entire nearby family.
Their centers need not be attracting. The proof includes an empty
reference set.
-/

@[expose] public section
noncomputable section
namespace CQL.Persistence
open Filter Set Metric Isolation
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} {l : Filter ι} {U D A : Set E} {F : E → E} {G : ι → E → E}

theorem uniform_regions (hA : A.Finite) (ha : A ⊆ interior D) (hs : D ⊆ U)
    (hu : IsOpen U) (hf : ∀ p ∈ A, ContDiffAt ℝ 1 F p)
    (hh : ∀ p ∈ A, ∀ z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ, z.re ≠ 0)
    (hg : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 1 (G i) x)
    (hc : ∀ L ⊆ U, IsCompact L → ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ x ∈ L, ‖fderiv ℝ (G i) x - fderiv ℝ F x‖ < ε) :
    ∃ V : A → Set E, (∀ a, IsOpen (V a)) ∧ (∀ a : A, (a : E) ∈ V a) ∧
      (∀ a, V a ⊆ interior D) ∧ Pairwise (fun a b => Disjoint (V a) (V b)) ∧
      ∀ᶠ i in l, ∀ a, Isolating (G i) (V a) := by
  let _ : Finite A := hA
  choose r hr hi using fun a : A =>
    neighborhood (hu.mem_nhds (hs (interior_subset (ha a.property)))) (hf a a.property)
      (hh a a.property) (fun i x hx => (hg i x hx).differentiableAt one_ne_zero) hc
  let W (a : A) := ball (a : E) (r a) ∩ interior D
  obtain ⟨V,ho,hm,hsub,hdis⟩ := separate hA W (fun _ => isOpen_ball.inter isOpen_interior)
    (fun a => ⟨mem_ball_self (hr a),ha a.property⟩)
  refine ⟨V,ho,hm,fun a => (hsub a).trans inter_subset_right,hdis,?_⟩
  filter_upwards [eventually_all.mpr hi] with i h
  exact fun a K hk => h a K (hk.trans ((hsub a).trans inter_subset_left))

end CQL.Persistence
