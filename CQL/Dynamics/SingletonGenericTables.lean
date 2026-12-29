module

public import CQL.Equilibrium.SingletonGenericPayoffs
public import CQL.Dynamics.GroupSelection
import Mathlib.Tactic.FunProp

/-! December Main Theorem 6(i). Joint variation of the whole incidence
payoff table at a fixed menu law. Appendix D.9 additionally handles
every slice with the competitive payoffs held fixed. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def selectorMeanForm (a : Selector T.support) (i : S) : (Incidence T.support → ℝ) →ₗ[ℝ] ℝ :=
  (selectionMass T (pureProfile a) i)⁻¹ •
    ∑ ω : Menu T.support, (T.parameters.mass ω * (pureProfile a).val ω i) •
      LinearMap.proj (⟨ω,a ω⟩ : Incidence T.support)

theorem selectorMeanForm_apply (a : Selector T.support) (i : S) (π : Incidence T.support → ℝ) :
    selectorMeanForm T a i π = baseMean (withPayoffs T π) (pureProfile a) i := by
  rw [selectorMeanForm,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,baseMean,
    profileRewardMass_eq_sum_univ,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases he : i = (a ω).val
  · subst i
    rw [payoff0_of_mem (withPayoffs T π) ω.property (a ω).property]
    rfl
  · have zero : (pureProfile a).val ω i = 0 := by simp [he]
    change (T.parameters.mass ω * (pureProfile a).val ω i) * π ⟨ω,a ω⟩ =
      T.parameters.mass ω * (pureProfile a).val ω i * payoff0 (withPayoffs T π) ω.val i
    rw [zero,mul_zero,zero_mul,zero_mul]

theorem selectorMeanForm_constant (h : Assumptions T) (a : Selector T.support) (i : S) (u : S → ℝ) :
    selectorMeanForm T a i (fun e => u e.2.val) = u i := by
  let π := fun e : Incidence T.support => u e.2.val
  rw [selectorMeanForm_apply,baseMean]
  apply (div_eq_iff (selection_pos_of_singletons T h.singleton (pureProfile a) i).ne').mpr
  change profileRewardMass (withPayoffs T π) (pureProfile a) i = u i * selectionMass T (pureProfile a) i
  rw [profileRewardMass,mul_comm,selectionMass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [payoff0_of_mem (withPayoffs T π) ω.property (mem_menusFor.mp hω)]
  rfl

theorem selectorMeanForm_ne (h : Assumptions T) (a : Selector T.support) {i j : S} (ne : i ≠ j) :
    selectorMeanForm T a i ≠ selectorMeanForm T a j := by
  intro he
  let u := fun s : S => if s = i then (1:ℝ) else 0
  have eq := DFunLike.congr_fun he (fun e : Incidence T.support => u e.2.val)
  rw [selectorMeanForm_constant T h,selectorMeanForm_constant T h] at eq
  simp [u,ne.symm] at eq

def genericPayoffTables : Set (Incidence T.support → ℝ) :=
  {π | ∀ a i j, i ≠ j → selectorMeanForm T a i π ≠ selectorMeanForm T a j π}

theorem genericPayoffTables_full (h : Assumptions T) :
    IsOpen (genericPayoffTables T) ∧ Dense (genericPayoffTables T) ∧
    ∀ᵐ π ∂volume, π ∈ genericPayoffTables T := by
  have full : ∀ᵐ π ∂volume, π ∈ genericPayoffTables T := by
    simp only [genericPayoffTables,Set.mem_ofPred_eq,ae_all_iff]
    intro a i j ne
    rw [ae_iff]
    simp only [not_not]
    have hk : (selectorMeanForm T a i - selectorMeanForm T a j).ker ≠ ⊤ :=
      fun he => selectorMeanForm_ne T h a ne (sub_eq_zero.mp (LinearMap.ker_eq_top.mp he))
    exact measure_mono_null (fun _ hx => sub_eq_zero.mpr hx) (Measure.addHaar_submodule volume _ hk)
  refine ⟨?_,Measure.dense_of_ae full,full⟩
  unfold genericPayoffTables
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => ?_
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases he : i = j
  · simp [he]
  simp only [he,ne_eq,not_false_eq_true,true_implies]
  exact isOpen_ne_fun (selectorMeanForm T a i).continuous_of_finiteDimensional
    (selectorMeanForm T a j).continuous_of_finiteDimensional

theorem generic_payoff_ranking {π : Incidence T.support → ℝ} (gen : π ∈ genericPayoffTables T) :
    ∀ᶠ z : ℝ in atBot, ∀ a : Selector T.support,
      Function.Injective (selectorValues (withPayoffs T π) a z) := by
  apply eventually_all.mpr
  intro a
  change ∀ᶠ z : ℝ in atBot, ∀ ⦃i j⦄, selectorValues (withPayoffs T π) a z i =
    selectorValues (withPayoffs T π) a z j → i = j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let b := baseMean (withPayoffs T π) (pureProfile a)
  let c := singletonShare T (pureProfile a)
  by_cases ne : i = j
  · exact .of_forall fun _ _ => ne
  by_cases same : c i = c j
  · have sep : b i ≠ b j := by
      unfold b
      rw [← selectorMeanForm_apply,← selectorMeanForm_apply]
      exact gen a i j ne
    refine .of_forall fun z he => ?_
    change b i + c i*z = b j + c j*z at he
    rw [same] at he
    exact (sep (add_right_cancel he)).elim
  · filter_upwards [eventually_lt_atBot ((b j - b i)/(c i - c j))] with z hz
    intro he
    change b i + c i*z = b j + c j*z at he
    exact (hz.ne ((eq_div_iff (sub_ne_zero.mpr same)).mpr (by linarith only [he]))).elim

/-- The order of quantifiers is fixed probabilities, one selector per
minimal hitting set, then a generic table and finally a common shift tail. -/
theorem generic_hitting_tables (h : Assumptions T) :
    ∃ a : ↥(hittingFamily T) → Selector T.support,
      (∀ H, HitSelector T h H.val (a H)) ∧ ∀ π ∈ genericPayoffTables T, ∀ᶠ z : ℝ in atBot,
      ∀ H, Function.Injective (selectorValues (withPayoffs T π) (a H) z) ∧
        IsStrictVE (shift (withPayoffs T π) z) (selectorValues (withPayoffs T π) (a H) z) ∧
        ∀ i ∈ H.val, ∀ j ∉ H.val, selectorValues (withPayoffs T π) (a H) z j <
          selectorValues (withPayoffs T π) (a H) z i := by
  obtain ⟨a,ha,_⟩ := (hitting_equilibria T h).2
  refine ⟨a,ha,?_⟩
  intro π gen
  let U := withPayoffs T π
  have hu : Assumptions U := ⟨h.two,h.connected,h.singleton⟩
  filter_upwards [eventually_lt_atBot (-payoffRange U / hittingGap U hu),
    generic_payoff_ranking T gen] with z hz inj
  intro H
  have ha' : HitSelector U hu H.val (a H) := by
    obtain ⟨wins,inside,outside,within,across⟩ := ha H
    exact ⟨wins,inside,outside,within,across⟩
  obtain ⟨sel,ve,_,order⟩ := hit_selector_ve U hu ha' hz
  exact ⟨inj _,⟨a H,sel,ve,(inj _).injOn⟩,order⟩

end CQL.HighSingleton
