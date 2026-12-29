module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Comparing logarithms along a continuous family of plane paths

For the sparse persistence argument in Appendix B.1 of the December 24 manuscript,
physical pages 66–67. The parameter space can be the entire zero set of one equation.
No manifold structure or local connectedness of this set is needed.
-/

@[expose] public section
noncomputable section

open scoped unitInterval Real
namespace CQL.SparseBox

/-- Two continuous logarithms whose exponentials have constant ratio have
constant difference along an interval. -/
private theorem difference_constant {f g : I → ℂ} (hf : Continuous f) (hg : Continuous g)
    {c : ℂ} (he : ∀ s, Complex.exp (f s) / Complex.exp (g s) = c) :
    f 1 - g 1 = f 0 - g 0 := by
  refine Complex.isCoveringMap_exp.const_of_comp (g := fun s => f s - g s)
    (hf.sub hg) (fun s t => Subtype.ext ?_) 1 0
  change Complex.exp (f s - g s) = Complex.exp (f t - g t)
  rw [Complex.exp_sub, Complex.exp_sub, he s, he t]

/-- The angular increment left after subtracting the change in principal
arguments varies continuously with the path. It avoids π. Its value on paths
missing the negative real ray is zero. On paths missing the positive real ray
it can be read from the signs at the two ends. -/
theorem exists_log_jump {K : Type*} [TopologicalSpace K]
    (P : I × K → ℂ) (hc : Continuous P) (hn : ∀ z, P z ≠ 0)
    (h₀ : ∀ z, P (0,z) ∈ Complex.slitPlane) (h₁ : ∀ z, P (1,z) ∈ Complex.slitPlane) :
    ∃ w : K → ℝ, Continuous w ∧ (∀ z, w z ≠ π) ∧
      (∀ z, (∀ s, P (s,z) ∈ Complex.slitPlane) → w z = 0) ∧
      (∀ z, (∀ s, -P (s,z) ∈ Complex.slitPlane) →
        0 < (P (0,z)).im → (P (1,z)).im < 0 → w z = 2 * π) ∧
      (∀ z, (∀ s, -P (s,z) ∈ Complex.slitPlane) →
        (P (0,z)).im < 0 → 0 < (P (1,z)).im → w z = -(2 * π)) := by
  let H : C(I × K, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨P z, hn z⟩, hc.subtype_mk _⟩
  let G : C(K, ℂ) :=
    ⟨fun z => Complex.log (P (0,z)), (hc.comp (continuous_const.prodMk continuous_id)).clog h₀⟩
  let p := fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})
  have h0 : ∀ z, H (0,z) = p (G z) := fun z => Subtype.ext (Complex.exp_log (hn (0,z))).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy H G h0
  have lift : p ∘ L = H := Complex.isCoveringMap_exp.liftHomotopy_lifts H G h0
  have hL (q) : Complex.exp (L q) = P q := congrArg Subtype.val (congrFun lift q)
  have init : ∀ z, L (0,z) = Complex.log (P (0,z)) :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H G h0
  let D (z : K) := L (1,z) - Complex.log (P (1,z))
  have hD : Continuous D :=
    (L.continuous.comp (continuous_const.prodMk continuous_id)).sub
      ((hc.comp (continuous_const.prodMk continuous_id)).clog h₁)
  have turn (z : K) (hs : ∀ s, -P (s,z) ∈ Complex.slitPlane) :
      (L (1,z)).im - (-P (1,z)).arg = (P (0,z)).arg - (-P (0,z)).arg := by
    have e := difference_constant (f := fun s => L (s,z)) (g := fun s => Complex.log (-P (s,z)))
      (by fun_prop) ((show Continuous fun s : I => -P (s,z) by fun_prop).clog hs)
      (c := -1) (fun s => by
        rw [hL, Complex.exp_log (neg_ne_zero.mpr (hn _)), div_neg, div_self (hn _)])
    simpa only [Complex.sub_im, Complex.log_im, init] using congrArg Complex.im e
  refine ⟨fun z => (D z).im, Complex.continuous_im.comp hD, ?_, ?_, ?_, ?_⟩
  · intro z he
    change (D z).im = π at he
    have ex : Complex.exp (D z) = 1 := by
      unfold D
      rw [Complex.exp_sub, hL, Complex.exp_log (hn _), div_self (hn _)]
    have hz := Complex.log_exp (x := D z) (by rw [he]; linarith [Real.pi_pos]) he.le
    rw [ex, Complex.log_one] at hz
    rw [← hz, Complex.zero_im] at he
    exact Real.pi_pos.ne he
  · intro z hs
    have e := difference_constant (f := fun s => L (s,z)) (g := fun s => Complex.log (P (s,z)))
      (by fun_prop) ((show Continuous fun s : I => P (s,z) by fun_prop).clog hs)
      (c := 1) (fun s => by rw [hL, Complex.exp_log (hn _), div_self (hn _)])
    change (L (1,z) - Complex.log (P (1,z))).im = 0
    rw [e, init, sub_self, Complex.zero_im]
  · intro z hs hleft hright
    have e := turn z hs
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hleft,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hright] at e
    simp only [D, Complex.sub_im, Complex.log_im]
    linarith
  · intro z hs hleft hright
    have e := turn z hs
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hleft,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hright] at e
    simp only [D, Complex.sub_im, Complex.log_im]
    linarith

end CQL.SparseBox
