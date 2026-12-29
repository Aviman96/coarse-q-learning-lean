module

public import CQL.ExceptionalArcs.Transcendence
public import CQL.ExceptionalArcs.Pencil
public import CQL.Direct.AllFibers

/-!
# Finiteness of the full determinant-zero locus

December 24, lines 2824–2831 and 2857–2874. The real exponential test
has no auxiliary complex eigenvalue coordinate. Its sensitivity projection
is countable by the differential obstruction and finite by the proved
projection theorem. Every fiber is finite, including every exceptional one.
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open ExpTangent RealExp Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def locus : Set (Domain S) := {x | IsSVE T x.1 x.2 ∧ testDet T x.1 x.2 = 0}

def levels : Set ℝ := (fun x : Domain S => (x.1 : ℝ)) '' locus T

theorem locus_countable : (locus T).Countable := by
  apply (algebraic_pairs_countable T (parameters_finite T 1).countable Subset.rfl).mono
  exact fun _ hx => ⟨hx.1,testDet_algebraic T hx.2⟩

/-- At every point of the domain, there are arbitrarily close parameters
where the Kronecker-sum determinant does not vanish. -/
theorem Arc.frequently_det_ne {T : ReducedTree S} {I : Set ℝ} {β : ℝ → Sensitivity}
    {v : ℝ → Valuation S} (h : Arc T I β v) {t : ℝ} (ht : t ∈ I) :
    ∃ᶠ s in 𝓝 t, testDet T (β s) (v s) ≠ 0 :=
  ((h.avoids_countable (locus_countable T) ht).and_eventually (h.isOpen.eventually_mem ht)).mono
    fun s hs he => hs.1 ⟨h.equilibrium s hs.2,he⟩

/-- The equilibrium graph and the exceptional locus are each the zero set
of a single term in the real exponential language with parameters. -/
theorem graph_term :
    Term (residual T) ∧ ∀ x : Domain S, residual T x = 0 ↔ IsSVE T x.1 x.2 :=
  ⟨residual_term T,fun _ => residual_zero T _ _⟩

theorem determinant_term : Term (fun x : Domain S => testDet T x.1 x.2) := by
  unfold testDet
  apply Term.det
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [pairSum_apply]
  exact ((jacobian_term T i k).mul (.parameter _)).add
    ((Term.parameter _).mul (jacobian_term T j l))

def locusTest (x : Domain S) : ℝ := residual T x + testDet T x.1 x.2 ^ 2

theorem locus_term : Term (locusTest T) := by
  unfold locusTest
  simp only [sq]
  exact (residual_term T).add ((determinant_term T).mul (determinant_term T))

theorem locus_iff (x : Domain S) : locusTest T x = 0 ↔ x ∈ locus T := by
  rw [locusTest,add_eq_zero_iff_of_nonneg (residual_nonneg T x) (sq_nonneg _),
    (graph_term T).2 x,sq_eq_zero_iff]
  rfl

theorem levels_projection : levels T = zeroProjection (locusTest T) := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.1,rfl,x.2,(locus_iff T x).mpr hx⟩
  · rintro ⟨β,rfl,v,h⟩
    exact ⟨(β,v),(locus_iff T _).mp h,rfl⟩

theorem levels_finite : (levels T).Finite := by
  have hc : (levels T).Countable := (locus_countable T).image _
  rw [levels_projection] at hc ⊢
  exact Direct.finite_countable_projection (locus_term T) hc

theorem locus_finite : (locus T).Finite := by
  have hβ := (levels_finite T).preimage NNReal.coe_injective.injOn
  apply (hβ.biUnion (fun β _ => (Direct.finite_all_fibers T β).image (fun v => (β,v)))).subset
  rintro ⟨β,v⟩ hx
  have hm : β ∈ NNReal.toReal ⁻¹' levels T := ⟨(β,v),hx,rfl⟩
  exact mem_biUnion hm ⟨v,hx.1,rfl⟩

theorem levels_positive : levels T ⊆ Ioi 0 := by
  rintro _ ⟨⟨β,v⟩,⟨_,h⟩,rfl⟩
  suffices β ≠ 0 from (show (0 : Sensitivity) < β from lt_of_le_of_ne bot_le this.symm)
  rintro rfl
  rw [testDet_zero_sensitivity] at h
  exact pow_ne_zero _ (neg_ne_zero.mpr two_ne_zero) h

/-- The actual nonhyperbolicity set is only asserted to be contained in
the projection of (B.7). -/
theorem exceptional_subset : exceptional T ⊆ levels T := by
  rintro _ ⟨β,rfl,v,hv,hbad⟩
  unfold HyperbolicSpectrum at hbad
  push Not at hbad
  obtain ⟨z,hz,hr⟩ := hbad
  exact ⟨(β,v),⟨hv,testDet_of_imaginary_root T hz hr⟩,rfl⟩

theorem hyperbolic_off_levels {β : Sensitivity} (hb : (β : ℝ) ∉ levels T)
    {v : Valuation S} (hv : IsSVE T β v) :
    HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
    HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v)) :=
  hyperbolic_outside T (fun h => hb (exceptional_subset T h)) hv

end CQL.ExceptionalArcs
