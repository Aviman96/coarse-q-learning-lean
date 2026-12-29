module

public import CQL.RegularParameters.Category
public import CQL.Projection.Projection
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Dimension and closure for finite existential real exponential tests

December 24, Appendix B, lines 2931–2940. No general cell decomposition is
assumed. We use the proved one-coordinate projection theorem on interval
restrictions and pass to arbitrary finite coordinate projections by induction.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open CQL.Orientation CQL.Projection CQL.RealExp Set Function MeasureTheory

universe u

variable {I J : Type u}

/-- The coordinates can be selected in any order. The other coordinates are
unrestricted existential witnesses for a scalar equation. -/
def project (p : J → I) (f : Space I → ℝ) : Set (Space J) :=
  (fun x => x ∘ p) '' {x | f x = 0}

def IsTest (A : Set (Space J)) : Prop :=
  ∃ (I : Type u), Finite I ∧ ∃ (p : J → I) (f : Space I → ℝ), Scalar f ∧ A = project p f

/-- Also covers nested exponential, total division and a nonnegative coordinate. -/
theorem term_test [Finite I] {f : Domain I → ℝ} (h : Term f) (p : J → I) :
    IsTest ((fun x : Domain I => x.2 ∘ p) '' {x | f x = 0}) := by
  obtain ⟨A,hA,c,v,hc,hv,ht,hs⟩ := encode_term h
  refine ⟨Option (Variables I A),inferInstance,fun j => some (some (.inl (p j))),
    constraint c v,scalar_constraint hc hv,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := ht x
    exact ⟨stack (Real.sqrt x.1) (assign x z),constraint_zero.mpr
      ⟨(Real.sq_sqrt x.1.property).symm,hz,(hs x z hz).trans hx⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨he,hc',hv'⟩ := constraint_zero.mp hw
    obtain ⟨x,z,hz⟩ := unassign (tail w) (show 0 ≤ w (some none) by rw [he]; exact sq_nonneg _)
    rw [← hz] at hc' hv'
    exact ⟨x,(hs x z hc').symm.trans hv',funext fun j => congrFun hz (some (.inl (p j)))⟩

theorem positive_iff (r : ℝ) : 0 < r ↔ ∃ z : ℝ, r * z ^ 2 = 1 := by
  constructor
  · intro h
    exact ⟨Real.sqrt r⁻¹,by rw [Real.sq_sqrt (inv_nonneg.mpr h.le),mul_inv_cancel₀ h.ne']⟩
  · rintro ⟨z,hz⟩
    exact lt_of_not_ge fun hn => one_pos.not_ge (hz ▸ mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg z))

private def restrictInterval (i : I) (f : Space I → ℝ) (a b : ℝ)
    (z : Up (Option I)) : ℝ :=
  (f (tail (tail z)))^2 +
    (((tail (tail z) i - a) * (z none)^2 - 1)^2 +
      ((b - tail (tail z) i) * (z (some none))^2 - 1)^2)^2

variable {f : Space I → ℝ}

private theorem scalar_interval (h : Scalar f) (i : I) (a b : ℝ) :
    Scalar (restrictInterval i f a b) := by
  have hc := ((Scalar.coord i).reindex some).reindex some
  exact ((h.reindex some).reindex some).square.add
    (((((hc.sub (.const a)).mul (Scalar.coord none).square).sub (.const 1)).square.add
      ((((Scalar.const b).sub hc).mul (Scalar.coord (some none)).square).sub
        (.const 1)).square).square)

private theorem interval_equation (i : I) (a b : ℝ) (z : Up (Option I)) :
    restrictInterval i f a b z = 0 ↔
      f (tail (tail z)) = 0 ∧
        (tail (tail z) i - a) * (z none)^2 = 1 ∧
        (b - tail (tail z) i) * (z (some none))^2 = 1 := by
  rw [restrictInterval,sq_add_sq_eq_zero,sq_add_sq_eq_zero,sub_eq_zero,sub_eq_zero]

private theorem interval_image {X : Type*} (i : I) (a b : ℝ) (q : Space I → X) :
    q '' {x | f x = 0 ∧ x i ∈ Ioo a b} =
      (fun z => q (tail (tail z))) '' {z | restrictInterval i f a b z = 0} := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hl,hr⟩,rfl⟩
    obtain ⟨s,hs⟩ := (positive_iff _).mp (sub_pos.mpr hl)
    obtain ⟨t,ht⟩ := (positive_iff _).mp (sub_pos.mpr hr)
    exact ⟨stack s (stack t x),(interval_equation _ _ _ _).mpr ⟨hx,hs,ht⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hf,hs,ht⟩ := (interval_equation _ _ _ _).mp hz
    exact ⟨tail (tail z),⟨hf,sub_pos.mp ((positive_iff _).mpr ⟨_,hs⟩),
      sub_pos.mp ((positive_iff _).mpr ⟨_,ht⟩)⟩,rfl⟩

private theorem unary [Fintype I] (hf : Scalar f) (i : I) : LocalInterior (shadow i f) := by
  intro U hu hn hU
  obtain ⟨a,b,hab,hs⟩ := hu.exists_Ioo_subset hn
  have he : Ioo a b ∩ shadow i f =
      shadow (some (some i)) (restrictInterval i f a b) := by
    refine Eq.trans ?_ (interval_image i a b (fun x => x i) (f := f) |>.trans ?_)
    · ext t
      constructor
      · rintro ⟨ht,x,rfl,hx⟩
        exact ⟨x,⟨hx,ht⟩,rfl⟩
      · rintro ⟨x,⟨hx,ht⟩,rfl⟩
        exact ⟨ht,x,rfl,hx⟩
    · ext t
      simp only [shadow,mem_ofPred_eq,mem_image,tail,and_comm]
  obtain ⟨e,h⟩ := scalar_interval hf i a b
  have hh := projection_test h (some (some i))
  rw [← he] at hh
  rcases hh with hh | ⟨l,r,hlr,hl⟩
  · have hc : Ioo a b ⊆ shadow i f := by
      intro t ht
      have he' : t ∈ closure (Ioo a b ∩ shadow i f) :=
        isOpen_Ioo.inter_closure ⟨ht,hU (hs ht)⟩
      rw [hh.isClosed.closure_eq] at he'
      exact he'.2
    exact (nonempty_Ioo.mpr hab).mono (subset_inter hs (interior_maximal hc isOpen_Ioo))
  · exact (nonempty_Ioo.mpr hlr).mono (subset_inter ((hl.trans inter_subset_left).trans hs)
      (interior_maximal (hl.trans inter_subset_right) isOpen_Ioo))

private theorem scalar_sum {K : Type*} (s : Finset K) {g : K → Space I → ℝ}
    (h : ∀ k, Scalar (g k)) : Scalar (fun x => ∑ k ∈ s, g k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Scalar.const (ι := I) 0)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih

private def split (i : I) (p : J → I) (f : Space I → ℝ) : Set (ℝ × Space J) :=
  (fun x => (x i,x ∘ p)) '' {x | f x = 0}

private theorem split_strip (i : I) (p : J → I) (a b : ℝ) :
    strip (split i p f) a b =
      project (fun j => some (some (p j))) (restrictInterval i f a b) := by
  refine Eq.trans ?_ (interval_image i a b (fun x => x ∘ p))
  ext y
  constructor
  · rintro ⟨t,ht,x,hx,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨x,⟨hx,ht⟩,rfl⟩
  · rintro ⟨x,⟨hx,ht⟩,rfl⟩
    exact ⟨x i,ht,x,hx,rfl⟩

private theorem split_fiber [Fintype I] [Fintype J] (hf : Scalar f)
    (i : I) (p : J → I) (y : Space J) : LocalInterior (fiber (split i p f) y) := by
  let g (x : Space I) := (f x)^2 + (∑ j, (x (p j) - y j)^2)^2
  have hg : Scalar g := hf.square.add
    (scalar_sum Finset.univ (g := fun j x => (x (p j) - y j)^2)
      (fun j => ((Scalar.coord _).sub (.const _)).square)).square
  have he (x : Space I) : g x = 0 ↔ f x = 0 ∧ x ∘ p = y := by
    unfold g
    rw [sq_add_sq_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sub_eq_zero,funext_iff]
  have ha : fiber (split i p f) y = shadow i g := by
    ext t
    simp only [fiber,split,shadow,mem_ofPred_eq,mem_image,Prod.mk.injEq,he]
    exact exists_congr fun _ => and_left_comm
  rw [ha]
  exact unary hg i

private theorem split_compact [Fintype I] (hf : Scalar f) (i : I) (p : J → I) :
    IsSigmaCompact (split i p f) := by
  obtain ⟨e,h⟩ := hf
  have hc : IsClosed {x | f x = 0} := isClosed_eq (h.smooth ()).continuous continuous_const
  exact IsSigmaCompact.image ((continuous_apply i).prodMk (continuous_pi fun j =>
    continuous_apply (p j))) (isSigmaCompact_univ.of_isClosed_subset hc (subset_univ _))

theorem IsTest.localInterior [Fintype J] {A : Set (Space J)} (h : IsTest A) :
    LocalInterior A := by
  classical
  induction m : Fintype.card J using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    rcases isEmpty_or_nonempty J with hem | hne
    · exact localInterior_of_closed (isClosed_discrete _)
    obtain ⟨j⟩ := hne
    obtain ⟨I,hI,p,f,hf,rfl⟩ := h
    let _ := Fintype.ofFinite I
    let q : {k // k ≠ j} → I := fun k => p k.val
    apply LocalInterior.of_image (Homeomorph.funSplitAt ℝ j)
    rw [project,image_image]
    change LocalInterior (split (p j) q f)
    apply localInterior_product (split_compact hf _ _) _ (split_fiber hf _ _)
    intro a b
    rw [split_strip]
    have hlt : Fintype.card {k // k ≠ j} < n :=
      m ▸ Fintype.card_subtype_lt (p := fun k => k ≠ j) (x := j) (fun h => h rfl)
    exact ih _ hlt ⟨_,inferInstance,_,_,scalar_interval hf _ _ _,rfl⟩ rfl

/-- Strict loss of dimension in terms of coordinate projections. -/
def LowerDimension [Fintype J] (A : Set (Space J)) : Prop :=
  ∀ (n : ℕ) (p : Fin n ↪ J), (interior ((fun x => x ∘ p) '' A)).Nonempty → n < Fintype.card J

theorem lowerDimension_of_interior [Fintype J] {A : Set (Space J)}
    (h : interior A = ∅) : LowerDimension A := by
  intro n p hn
  by_cases hp : Surjective p
  · let e := Equiv.ofBijective p ⟨p.injective,hp⟩
    let d := (Homeomorph.piCongrLeft (Y := fun _ : J => ℝ) e).symm
    change (interior (d '' A)).Nonempty at hn
    rw [← d.image_interior,h,image_empty] at hn
    exact hn.elim (fun _ h' => h'.elim)
  · simpa only [Fintype.card_fin] using
      Fintype.card_lt_of_injective_not_surjective p p.injective hp

/-- A null existential test has nowhere dense closure. Even its closure
has no full-dimensional coordinate projection with nonempty interior. -/
theorem null_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [Fintype J]
    {μ : Measure X} [μ.IsOpenPosMeasure] {A : Set X} (e : X ≃ₜ Space J)
    (ht : IsTest (e '' A)) (hn : μ A = 0) :
    IsNowhereDense A ∧ LowerDimension (e '' A) ∧ LowerDimension (e '' closure A) := by
  have hi := μ.interior_eq_empty_of_null hn
  have hd := (LocalInterior.of_image e ht.localInterior).nowhere_dense hi
  refine ⟨hd,lowerDimension_of_interior ?_,lowerDimension_of_interior ?_⟩
  · rw [← e.image_interior,hi,image_empty]
  · rw [← e.image_interior,show interior (closure A) = ∅ from hd,image_empty]

/-- The same conclusion for any finite list of tests, with no bound on
the number or size of the existential witnesses for each test. -/
theorem finite_null_tests {X K : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Finite K] [Fintype J] {μ : Measure X} [μ.IsOpenPosMeasure] {A : K → Set X}
    (e : X ≃ₜ Space J) (ht : ∀ k, IsTest (e '' A k)) (hn : μ (⋃ k, A k) = 0) :
    IsNowhereDense (closure (⋃ k, A k)) ∧ LowerDimension (e '' closure (⋃ k, A k)) := by
  have hd : IsNowhereDense (⋃ k, A k) :=
    .iUnion fun k => (null_test e (ht k) (measure_mono_null (subset_iUnion A k) hn)).1
  refine ⟨hd.closure,lowerDimension_of_interior ?_⟩
  rw [← e.image_interior,show interior (closure (⋃ k, A k)) = ∅ from hd,image_empty]

end CQL.RegularParameters
