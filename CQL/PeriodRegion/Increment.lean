module

public import CQL.Quotient.Secants
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Abel

/-!
# Logarithmic increments on a compact interval

A continuous logarithm is required only along the path. Endpoint
differences are independent of its additive ambiguity.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology
variable {γ : ℝ → ℂ} {a b c : ℝ} {y z : ℂ}

def LogOn (γ : ℝ → ℂ) (a b : ℝ) (y : ℂ) (L : ℝ → ℂ) : Prop :=
  ContinuousOn L (Icc a b) ∧ ∀ t ∈ Icc a b, Complex.exp (L t) = γ t - y

theorem log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℂ} (h : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ L : X → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = f t := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let g : C(X, ℂ) := ⟨f,h⟩
  have he : Complex.exp (Complex.log (f x)) = g x := Complex.exp_log (hn _)
  obtain ⟨L,⟨_,heq⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    g (a₀ := x) he (fun t => hn t)
  exact ⟨L,L.continuous,fun t => congrFun heq t⟩

theorem lift_interval (hc : Continuous γ) (hab : a ≤ b)
    (hn : ∀ t ∈ Icc a b, γ t ≠ y) : ∃ L, LogOn γ a b y L := by
  let r (t : ℝ) := max a (min b t)
  have he (t : ℝ) : r t ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hr : Continuous r := by unfold r; fun_prop
  obtain ⟨L,hL,h⟩ := log_lift ((hc.comp hr).sub (continuous_const (y := y)))
    (fun t => sub_ne_zero.mpr (hn _ (he t)))
  refine ⟨L,hL.continuousOn,fun t ht => ?_⟩
  simpa only [Pi.sub_apply,Function.comp_def,r,min_eq_right ht.2,max_eq_right ht.1] using h t

def inc (γ : ℝ → ℂ) (a b : ℝ) (y : ℂ) : ℂ := by
  classical
  exact if h : ∃ L, LogOn γ a b y L then (Classical.choose h) b - (Classical.choose h) a else 0

theorem LogOn.increment {L : ℝ → ℂ} (h : LogOn γ a b y L) (hab : a ≤ b) :
    inc γ a b y = L b - L a := by
  classical
  have he : ∃ R, LogOn γ a b y R := ⟨L,h⟩
  let R := Classical.choose he
  have hr : LogOn γ a b y R := Classical.choose_spec he
  have hsub : R b - L b = R a - L a := by
    apply Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc
      (hr.1.sub h.1) _ (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
    intro u hu v hv
    apply Subtype.ext
    change Complex.exp (R u - L u) = Complex.exp (R v - L v)
    rw [Complex.exp_sub,Complex.exp_sub,hr.2 u hu,hr.2 v hv,← h.2 u hu,← h.2 v hv,
      div_self (Complex.exp_ne_zero _),div_self (Complex.exp_ne_zero _)]
  rw [inc,dite_eq_left he]
  change R b - R a = _
  calc
    _ = (R b - L b) - (R a - L a) + (L b - L a) := by abel
    _ = _ := by rw [hsub,sub_self,zero_add]

end CQL.PeriodRegion
