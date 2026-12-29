module

public import CQL.Math.UpperRecurrence
public import CQL.Math.UniformRegions
public import CQL.Math.ContinuedZero

/-!
# Persistence of a finite hyperbolic recurrent set

December Lemma C.2, pp. 72–73, lines 3646–3700. Convergence of fields is
expressed on compact subsets of a shared neighborhood. The perturbing
parameter needs no differentiable structure. Disjoint open sets give
local uniqueness, and every continued equilibrium is an interior point.
-/

@[expose] public section
noncomputable section
namespace CQL.Persistence
open Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} {l : Filter ι} {U D : Set E} {F : E → E} {G : ι → E → E}
variable {Φ : ℝ → E → E} {Ψ : ι → ℝ → E → E}

def ContinuedAt (F G : E → E) (x y : E) : Prop :=
  G y = 0 ∧ HyperbolicSpectrum (complexCharacteristicRoots (fderiv ℝ G y).toLinearMap) ∧
  stableRootCount (complexCharacteristicRoots (fderiv ℝ G y).toLinearMap) =
    stableRootCount (complexCharacteristicRoots (fderiv ℝ F x).toLinearMap) ∧
  unstableRootCount (complexCharacteristicRoots (fderiv ℝ G y).toLinearMap) =
    unstableRootCount (complexCharacteristicRoots (fderiv ℝ F x).toLinearMap)

/-- All and only the branches from the benchmark recurrent set survive.
Neither a diagonalization nor the existence of backward flows on the
compact region is required. -/
theorem persistence (hD : IsCompact D) (hu : IsOpen U) (hs : D ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 F x) (hg : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 1 (G i) x)
    (hc : ∀ L ⊆ U, IsCompact L → ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ L,
      ‖G i x - F x‖ < ε ∧ ‖fderiv ℝ (G i) x - fderiv ℝ F x‖ < ε)
    (h : Forward D F Φ) (hm : ∀ᶠ i in l, Forward D (G i) (Ψ i))
    (hfin : (recurrent D Φ).Finite) (hint : recurrent D Φ ⊆ interior D)
    (hzero : ∀ p ∈ recurrent D Φ, F p = 0)
    (hh : ∀ p ∈ recurrent D Φ,
      HyperbolicSpectrum (complexCharacteristicRoots (fderiv ℝ F p).toLinearMap)) :
    ∃ (z : recurrent D Φ → ι → E) (V : recurrent D Φ → Set E),
      (∀ a, IsOpen (V a)) ∧ (∀ a, (a : E) ∈ V a) ∧ (∀ a, V a ⊆ interior D) ∧
      Pairwise (fun a b => Disjoint (V a) (V b)) ∧
      (∀ a, Tendsto (z a) l (𝓝 (a : E))) ∧
      ∀ᶠ i in l, Function.Injective (fun a => z a i) ∧
        range (fun a => z a i) = recurrent D (Ψ i) ∧
        (recurrent D (Ψ i)).Finite ∧
        (∀ a, z a i ∈ V a ∧ ContinuedAt F (G i) a (z a i) ∧
          {x ∈ V a | x ∈ D ∧ G i x = 0} = {z a i}) ∧
        ∀ u, Solution D (G i) u → ∃ a, Tendsto u atTop (𝓝 (z a i)) := by
  let _ : Finite (recurrent D Φ) := hfin
  have hd : recurrent D Φ ⊆ U := (hint.trans interior_subset).trans hs
  obtain ⟨V,ho,hx,hsub,hdis,hiso⟩ :=
    uniform_regions hfin hint hs hu (fun x ha => hf x (hd ha)) hh hg
      (fun L hl hk ε he => (hc L hl hk ε he).mono fun _ h' x hx => (h' x hx).2)
  choose z hz ht using fun a : recurrent D Φ =>
    continued_zero (hu.mem_nhds (hd a.property)) (hf _ (hd a.property))
      (hzero _ a.property) (hh _ a.property) hg hc
  have hnear : ∀ᶠ i in l, ∀ a : recurrent D Φ, z a i ∈ V a ∧ ContinuedAt F (G i) a (z a i) :=
    eventually_all.mpr fun a => ((hz a).eventually ((ho a).eventually_mem (hx a))).and (ht a)
  have hcover : recurrent D Φ ⊆ ⋃ a, V a :=
    fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hx ⟨p,hp⟩⟩
  have hupper := upper_recurrence hD (fun x ha => hf x (hs ha)) h
    (hm.mono fun i hi => ⟨hi,fun x ha => hg i x (hs ha)⟩)
    (fun ε he => (hc D hs hD ε he).mono fun _ h' x hx => (h' x hx).1)
    (isOpen_iUnion ho) hcover
  refine ⟨z,V,ho,hx,hsub,hdis,hz,?_⟩
  filter_upwards [hm,hnear,hupper,hiso] with i hi hn hu' hi'
  have hg' (x) (hx : x ∈ D) := hg i x (hs hx)
  obtain ⟨hinj,heq,hl⟩ := hi.locate (z := fun a => z a i) hD hg' ho hdis hu' hi'
    (fun a => ⟨(hn a).1,interior_subset (hsub a (hn a).1),(hn a).2.1⟩)
  have hr : (recurrent D (Ψ i)).Finite := heq ▸ finite_range _
  refine ⟨hinj,heq,hr,fun a => ⟨(hn a).1,(hn a).2,hl a⟩,?_⟩
  intro u hsol
  obtain ⟨p,hp,hlim⟩ := hi.converges hD hg' hr hsol
  obtain ⟨a,rfl⟩ := (show p ∈ range (fun a => z a i) by rwa [heq])
  exact ⟨a,hlim⟩

end CQL.Persistence
