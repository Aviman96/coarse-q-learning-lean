module

public import CQL.Projection.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Lifting a coordinate exponential to a graph

A new real variable has index none. On the graph of the designated
exponential it replaces every occurrence of this exponential. No
extension to the variable y is asserted to be positive.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation
open scoped ContDiff

abbrev Up (ι : Type*) := Space (Option ι)

variable {ι A : Type*}

def stack (t : ℝ) (x : Space ι) : Up ι
  | none => t
  | some i => x i

@[simp] theorem stack_first (t : ℝ) (x : Space ι) : stack t x none = t := rfl
@[simp] theorem stack_rest (t : ℝ) (x : Space ι) (i : ι) : stack t x (some i) = x i := rfl

def tail (z : Up ι) : Space ι := fun i => z (some i)
def graph (i : ι) (x : Space ι) : Up ι := stack (Real.exp (x i)) x
def level (i : ι) (z : Up ι) := z none - Real.exp (z (some i))

@[simp] theorem tail_stack (t : ℝ) (x : Space ι) : tail (stack t x) = x := rfl
@[simp] theorem tail_graph (i : ι) (x : Space ι) : tail (graph i x) = x := rfl

@[simp] theorem stack_eta (z : Up ι) : stack (z none) (tail z) = z := by
  funext k
  cases k <;> rfl

@[simp] theorem level_graph (i : ι) (x : Space ι) : level i (graph i x) = 0 := sub_self _

theorem eq_graph {i : ι} {z : Up ι} (hz : level i z = 0) : graph i (tail z) = z := by
  rw [graph, show (tail z) i = z (some i) from rfl, ← sub_eq_zero.mp hz, stack_eta]

theorem stack_inj {t s : ℝ} {x y : Space ι} :
    stack t x = stack s y ↔ t = s ∧ x = y := by
  constructor
  · intro h
    exact ⟨congrFun h none, congrArg tail h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem stack_zero {t : ℝ} {x : Space ι} : stack t x = 0 ↔ t = 0 ∧ x = 0 := by
  have hz : stack (0:ℝ) (0 : Space ι) = 0 := by
    funext j
    cases j <;> rfl
  exact (congrArg (stack t x = ·) hz.symm).to_iff.trans stack_inj

theorem Family.lift {e : List ι} {i : ι} {f : A → Space ι → ℝ}
    (h : Family (i :: e) f) :
    ∃ g : A → Up ι → ℝ, Family (e.map some) g ∧ ∀ a x, g a (graph i x) = f a x := by
  induction h with
  | coeff c => exact ⟨_, Family.coeff c, fun _ _ => rfl⟩
  | coord j => exact ⟨_, Family.coord (some j), fun _ _ => rfl⟩
  | @expo j hj =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, Family.coord none, fun _ _ => rfl⟩
    exact ⟨_, Family.expo (List.mem_map.mpr ⟨j,hj,rfl⟩), fun _ _ => rfl⟩
  | add _ _ h k =>
    obtain ⟨f,hf,ef⟩ := h
    obtain ⟨g,hg,eg⟩ := k
    exact ⟨_,hf.add hg,fun a x => congrArg₂ (· + ·) (ef a x) (eg a x)⟩
  | sub _ _ h k =>
    obtain ⟨f,hf,ef⟩ := h
    obtain ⟨g,hg,eg⟩ := k
    exact ⟨_,hf.sub hg,fun a x => congrArg₂ (· - ·) (ef a x) (eg a x)⟩
  | mul _ _ h k =>
    obtain ⟨f,hf,ef⟩ := h
    obtain ⟨g,hg,eg⟩ := k
    exact ⟨_,hf.mul hg,fun a x => congrArg₂ (· * ·) (ef a x) (eg a x)⟩

variable [Fintype ι]

theorem stack_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : E → Space ι} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => stack (f z) (g z)) := by
  apply contDiff_pi.mpr
  intro j
  cases j with
  | none => exact hf
  | some i => exact contDiff_pi.mp hg i

theorem graph_smooth (i : ι) : ContDiff ℝ ∞ (graph i) :=
  stack_smooth ((contDiff_apply ℝ (fun _ : ι => ℝ) i).exp) contDiff_id

theorem level_smooth (i : ι) : ContDiff ℝ ∞ (level i) :=
  (contDiff_apply ℝ (fun _ : Option ι => ℝ) none).sub
    ((contDiff_apply ℝ (fun _ : Option ι => ℝ) (some i)).exp)

theorem tail_smooth : ContDiff ℝ ∞ (tail (ι := ι)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Option ι => ℝ) (some i)

theorem level_deriv (i : ι) (z u : Up ι) :
    fderiv ℝ (level i) z u = u none - Real.exp (z (some i)) * u (some i) := by
  have hd (j : Option ι) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Option ι => ℝ) j z
  rw [show fderiv ℝ (level i) z = _ from ((hd none).sub (hd (some i)).exp).fderiv]
  rfl

end CQL.Projection
