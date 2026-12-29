module

public import CQL.BlockDeterminants.Blocks
public import CQL.BlockDeterminants.Transfer

/-!
# Simultaneous tests on the critical graph

At almost every base, a countable union of intersections with
polynomials relatively prime to the determinant suffices. The polynomials
need not be chosen measurably. The full locus must have the stated
regularity. We prove that regularity for the denominator and principal
cofactor tests.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical Set MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {a : Omitted H}

theorem negligible_of_polynomials {I : Type*} [Countable I]
    {B : Set (Chart a)} (hc : IsSigmaCompact B)
    (hz : ∀ x ∈ B, determinant a x = 0)
    (ht : ∀ᵐ w : Plane S, ∃ q : I → MvPolynomial (Free a) ℂ,
      (∀ i, IsRelPrime (polynomial a w) (q i)) ∧
      ∀ x, (w,x) ∈ B → ∃ i, realEval x (q i) = 0) : Negligible a B := by
  refine ⟨hc,hz,?_⟩
  filter_upwards [ht] with w hw
  obtain ⟨q,hq,ht⟩ := hw
  intro j
  refine measure_mono_null ?_ (measure_iUnion_null fun i => projection_null (hq i) j)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := ht x hx
  have hd : realEval x (polynomial a w) = 0 :=
    (eval_polynomial a (w,x)).trans (Complex.ofReal_eq_zero.mpr (hz _ hx))
  exact mem_iUnion.mpr ⟨i,x,⟨hd,hi⟩,rfl⟩

/-- A direct form for a continuous test, with no hypothesis about
measurability of a resultant or a Bézout identity. -/
theorem continuous_test (q : Plane S → MvPolynomial (Free a) ℂ)
    (hc : Continuous (fun x : Chart a => realEval x.2 (q x.1)))
    (hr : ∀ᵐ w, IsRelPrime (polynomial a w) (q w)) :
    Negligible a {x | determinant a x = 0 ∧ realEval x.2 (q x.1) = 0} := by
  refine negligible_of_polynomials (I := Unit) ?_ (fun _ hx => hx.1) ?_
  · apply isSigmaCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_eq (determinant_smooth a).continuous continuous_const).inter
      (isClosed_eq hc continuous_const)
  filter_upwards [hr] with w hw
  exact ⟨fun _ => q w,fun _ => hw,fun _ hx => ⟨(),hx.2⟩⟩

variable (a)

def passes (x : Chart a) : Prop :=
  Distinct H x.1 ∧ ∀ i, GraphConnected H → Active H i →
    minorValue (response a x) (Finset.univ.erase i) ≠ 0

def bad : Set (Chart a) := {x | determinant a x = 0 ∧ ¬passes a x}

/-- Evaluating a principal minor is equivalent to clearing every
coordinate outside the retained rows. -/
theorem cleared (x : Chart a) (s : Finset S) :
    minorValue (response a x) s =
      determinant a (x.1,fun e => if e.1 ∈ s then x.2 e else 0) := by
  let y (e : Free a) := if e.1 ∈ s then x.2 e else 0
  have h : (realEval x.2).comp (keep (K := ℂ) Sigma.fst s) = realEval y := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [realEval]
    intro e
    by_cases he : e.1 ∈ s <;> simp [y,realEval,he]
  apply Complex.ofReal_injective
  exact ((eval_minor a x s).symm.trans (DFunLike.congr_fun h (polynomial a x.1))).trans
    (eval_polynomial a (x.1,y))

theorem minor_continuous (s : Finset S) :
    Continuous (fun x => minorValue (response a x) s) := by
  simp_rw [cleared]
  refine (determinant_smooth a).continuous.comp
    (continuous_fst.prodMk (continuous_pi fun e => ?_))
  by_cases he : e.1 ∈ s
  · simp only [ite_eq_left he]
    exact (continuous_apply _).comp continuous_snd
  simp only [ite_eq_right he]
  exact continuous_const

theorem bad_closed : IsClosed (bad a) := by
  have hd : IsOpen {x : Chart a | Distinct H x.1} := by
    have eq : {x : Chart a | Distinct H x.1} =
        ⋂ ω : Menu H, ⋂ τ : Menu H, {x | Z x.1 ω.val = Z x.1 τ.val → ω = τ} := by
      ext x
      simp only [mem_ofPred_eq,mem_iInter,Distinct,Function.Injective]
    rw [eq]
    refine isOpen_iInter_of_finite fun ω => isOpen_iInter_of_finite fun τ => ?_
    by_cases h : ω = τ
    · simp [h]
    simp only [h,imp_false]
    exact isOpen_ne_fun
      ((continuous_iff_continuousAt.mpr fun w => (Z_analytic ω.val w).continuousAt).comp
        continuous_fst)
      ((continuous_iff_continuousAt.mpr fun w => (Z_analytic τ.val w).continuousAt).comp
        continuous_fst)
  have he : IsOpen {x | passes a x} := by
    simp only [passes,Set.ofPred_and,Set.ofPred_forall]
    refine hd.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (minor_continuous a _) continuous_const
  exact (isClosed_eq (determinant_smooth a).continuous continuous_const).inter he.isClosed_compl

theorem bad_negligible : Negligible a (bad a) := by
  classical
  refine negligible_of_polynomials (I := S)
    (isSigmaCompact_univ.of_isClosed_subset (bad_closed a) (subset_univ _)) (fun _ hx => hx.1) ?_
  filter_upwards [base_ae H] with w hw
  let q (i : S) := if GraphConnected H ∧ Active H i then
    minorPolynomial a w (Finset.univ.erase i) else 1
  refine ⟨q,?_,?_⟩
  · intro i
    by_cases h : GraphConnected H ∧ Active H i
    · rw [show q i = _ from ite_eq_left h]
      exact cofactor_coprime a h.1 hw.1 hw.2 h.2
    rw [show q i = 1 from ite_eq_right h]
    exact fun _ _ hd => isUnit_of_dvd_one hd
  intro x hx
  have hn := hx.2
  change ¬(Distinct H w ∧ ∀ i, GraphConnected H → Active H i →
    minorValue (response a (w,x)) (Finset.univ.erase i) ≠ 0) at hn
  rw [and_iff_right hw.2] at hn
  push Not at hn
  obtain ⟨i,hc,hi,he⟩ := hn
  refine ⟨i,?_⟩
  rw [show q i = _ from ite_eq_left (And.intro hc hi)]
  exact (eval_minor a (w,x) _).trans (Complex.ofReal_eq_zero.mpr he)

end CQL.BlockDeterminants
