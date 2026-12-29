module

public import CQL.DistinctFolds.Separation

/-!
# Generic tests on normalized subproblems

Every component has its own *full* vector of incidence payoffs.
Projection to those coordinates preserves almost-everywhere
assertions. Translate by a vector extending any local displacement,
apply Fubini, then undo one translation. The parameter maps also
depend continuously on all original positive masses.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical BlockDeterminants Set Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- A coordinate projection between finite payoff arrays. -/
theorem projection_ae {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {e : J → I} (he : Function.Injective e) {A : Set (J → ℝ)}
    (hm : MeasurableSet A) (ha : ∀ᵐ y, y ∈ A) :
    ∀ᵐ x : I → ℝ, x ∘ e ∈ A := by
  let L (y : J → ℝ) : I → ℝ := y ∘ Function.invFun e
  have hl (y : J → ℝ) : L y ∘ e = y := funext fun j => congrArg y (Function.leftInverse_invFun he j)
  let Q (x : I → ℝ) (y : J → ℝ) := (x + L y) ∘ e ∈ A
  have eq (x : I → ℝ) (y : J → ℝ) : (x + L y) ∘ e = y + x ∘ e := by
    change x ∘ e + L y ∘ e = _
    rw [hl,add_comm]
  have hQ : MeasurableSet {z : (I → ℝ) × (J → ℝ) | Q z.1 z.2} := by
    have hc : Continuous (fun z : (I → ℝ) × (J → ℝ) => (z.1 + L z.2) ∘ e) := by
      simp only [eq]
      exact continuous_snd.add (continuous_pi fun j => (continuous_apply (e j)).comp continuous_fst)
    exact hm.preimage hc.measurable
  have hall : ∀ᵐ x : I → ℝ, ∀ᵐ y : J → ℝ, Q x y := by
    refine .of_forall fun x => ?_
    simp only [Q,eq]
    rw [ae_iff,← measure_preimage_add_right volume (x ∘ e)] at ha
    exact ae_iff.mpr ha
  obtain ⟨y,hy⟩ := ((Measure.ae_ae_comm (p := Q) hQ).mp hall).exists
  rw [ae_iff,← measure_preimage_add_right volume (L y)]
  exact ae_iff.mp hy

def incidence (k : S) (e : Incidence (localSupport H k)) : Incidence H :=
  ⟨original e.1,⟨e.2.val.val,original_mem.mpr e.2.property⟩⟩

theorem incidence_injective (k : S) : Function.Injective (incidence (H := H) k) := by
  rintro ⟨ω,u⟩ ⟨τ,w⟩ he
  have h : ω = τ := original_injective (congrArg Sigma.fst he)
  subst τ
  have h' : u.val.val = w.val.val := congrArg (fun e => e.2.val) he
  exact congrArg (Sigma.mk ω) (Subtype.ext (Subtype.ext h'))

theorem incidence_nonempty (H : MenuSupport S) : Nonempty (Incidence H) := by
  obtain ⟨ω⟩ := H.nonempty_menu
  obtain ⟨i,hi⟩ := H.menu_ne _ ω.property
  exact ⟨⟨ω,i,hi⟩⟩

def restrictParameters (k : S) (p : Parameters H) : Parameters (localSupport H k) :=
  (blockTree ⟨H,p⟩ k).parameters

theorem restrict_table (k : S) (m : PositiveSimplex (Menu H)) (π : Incidence H → ℝ) :
    restrictParameters k (table m π) =
      table (normalized m k) (π ∘ incidence (H := H) k) := rfl

theorem normalized_continuous (k : S) :
    Continuous (fun m : PositiveSimplex (Menu H) => normalized m k) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun ω => ?_
  have h (τ : Menu (localSupport H k)) :
      Continuous (fun m : PositiveSimplex (Menu H) => m.val (original τ)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (h ω).div (continuous_finsetSum _ fun τ _ => h τ) fun m => (total_pos m k).ne'

theorem restrict_continuous (k : S) :
    Continuous (restrictParameters (H := H) k) := by
  have h := (parametersHomeomorphProd H).continuous
  have hc : Continuous (fun p : Parameters H => localPayoff p k) :=
    continuous_pi fun e => (continuous_apply (incidence (H := H) k e)).comp h.snd
  exact (parametersHomeomorphProd (localSupport H k)).symm.continuous.comp
    (((normalized_continuous k).comp h.fst).prodMk hc)

def testsSet (H : MenuSupport S) : Set (Parameters H) :=
  goodSet H ∩ (exceptional (chooseOmitted H) (bad (chooseOmitted H)))ᶜ ∩
    {p | GraphConnected H → p ∈ separatedSet H}

theorem tests_of_mem {p : Parameters H} (hp : p ∈ testsSet H) : Tests ⟨H,p⟩ :=
  ⟨hp.1.1,nondegenerate_of_avoid _ p hp.1.2,fun hc => distinct_levels (hp.2 hc)⟩

theorem tests_isGδ (H : MenuSupport S) : IsGδ (testsSet H) := by
  apply ((good_isGδ H).inter (bad_negligible (chooseOmitted H)).open_tests).inter
  by_cases hc : GraphConnected H
  · simpa only [hc,true_implies,Set.ofPred_mem_eq] using separated_isGδ H
  simp [hc]

theorem tests_ae (m : PositiveSimplex (Menu H)) :
    ∀ᵐ π : Incidence H → ℝ, table m π ∈ testsSet H := by
  have hs : ∀ᵐ π : Incidence H → ℝ, GraphConnected H → table m π ∈ separatedSet H := by
    by_cases hc : GraphConnected H
    · exact (section_ae hc m volume).mono fun _ h _ => h
    exact .of_forall fun _ h => (hc h).elim
  filter_upwards [fixed_ae m volume,(bad_negligible (chooseOmitted H)).section m,hs]
    with π hπ he hh
  exact ⟨⟨hπ,he⟩,hh⟩

def simultaneousSet (H : MenuSupport S) : Set (Parameters H) :=
  testsSet H ∩ ⋂ k : S, restrictParameters k ⁻¹' testsSet (localSupport H k)

theorem simultaneous_isGδ (H : MenuSupport S) : IsGδ (simultaneousSet H) :=
  (tests_isGδ H).inter (IsGδ.iInter fun k =>
    (tests_isGδ _).preimage (restrict_continuous k))

theorem allTests_of_mem {p : Parameters H} (hp : p ∈ simultaneousSet H) : AllTests ⟨H,p⟩ :=
  ⟨tests_of_mem hp.1,fun i => tests_of_mem (mem_iInter.mp hp.2 (rep i))⟩

theorem simultaneous_ae (m : PositiveSimplex (Menu H)) :
    ∀ᵐ π : Incidence H → ℝ, table m π ∈ simultaneousSet H := by
  have hall : ∀ᵐ π : Incidence H → ℝ, ∀ k : S,
      restrictParameters k (table m π) ∈ testsSet (localSupport H k) := by
    refine eventually_all.mpr fun k => ?_
    let _ := incidence_nonempty (localSupport H k)
    simp_rw [restrict_table]
    exact projection_ae (incidence_injective k)
      ((tests_isGδ _).preimage (table_continuous (normalized m k))).measurableSet
      (tests_ae (normalized m k))
  filter_upwards [tests_ae m,hall] with π h he
  exact ⟨h,mem_iInter.mpr he⟩

end CQL.DistinctFolds
