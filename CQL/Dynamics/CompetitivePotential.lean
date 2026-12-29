module

public import CQL.Equilibrium.Benchmark
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy potential on the supported menu simplices

December 24, C.1, pp. 71–72. Entries outside the given menu do not
enter the potential or its derivative. Derivatives are taken along
paths and may be one-sided. The rate formula does not require the
path to extend through an endpoint.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Set Regularity
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
variable (β : Sensitivity) (b : S → ℝ)

def Positive {H : MenuSupport S} (q : RawProfile H) : Prop :=
  ∀ ω i, i ∈ ω.val → 0 < q ω i

def total (q : RawProfile T.support) (i : S) : ℝ :=
  ∑ ω ∈ menusFor T.support i, T.parameters.mass ω * q ω i

theorem total_pos {q : RawProfile T.support} (h : Positive q) (i : S) :
    0 < total T q i :=
  Finset.sum_pos (fun ω hw => mul_pos (T.parameters.mass_pos ω)
    (h ω i (mem_menusFor.mp hw))) (menusFor_nonempty T.support i)

def potential (q : RawProfile T.support) : ℝ :=
  (∑ i, (b i * total T q i + premium T b i * Real.log (total T q i))) -
    (β : ℝ)⁻¹ * ∑ ω : Menu T.support, T.parameters.mass ω *
      ∑ i ∈ ω.val, q ω i * Real.log (q ω i)

def marginal (q : RawProfile T.support) (i : S) : ℝ :=
  b i + premium T b i / total T q i

def pairing (q r : RawProfile T.support) : ℝ :=
  ∑ ω : Menu T.support, T.parameters.mass ω *
    ∑ i ∈ ω.val, (marginal T b q i - (β : ℝ)⁻¹ * (1 + Real.log (q ω i))) * r ω i

theorem potential_continuousOn {X : Type*} [TopologicalSpace X] {K : Set X}
    {q : X → RawProfile T.support} (hq : ∀ x ∈ K, Positive (q x))
    (hc : ∀ ω i, i ∈ ω.val → ContinuousOn (fun x => q x ω i) K) :
    ContinuousOn (fun x => potential T β b (q x)) K := by
  have ht (i : S) : ContinuousOn (fun x => total T (q x) i) K :=
    continuousOn_finsetSum _ fun ω hw => continuousOn_const.mul (hc ω i (mem_menusFor.mp hw))
  refine ContinuousOn.sub (continuousOn_finsetSum _ fun i _ =>
    (continuousOn_const.mul (ht i)).add (continuousOn_const.mul ((ht i).log
      (fun x hx => (total_pos T (hq x hx) i).ne')))) ?_
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun ω _ =>
    continuousOn_const.mul (continuousOn_finsetSum _ fun i hi => ?_))
  exact (hc ω i hi).mul ((hc ω i hi).log fun x hx => (hq x hx ω i hi).ne')

theorem total_pairing (a : S → ℝ) (r : RawProfile T.support) :
    ∑ i, a i * total T r i =
      ∑ ω : Menu T.support, T.parameters.mass ω * ∑ i ∈ ω.val, a i * r ω i := by
  simp only [total,menusFor,Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [mul_ite,mul_zero]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairing_eq (q r : RawProfile T.support) :
    pairing T β b q r =
      (∑ i, marginal T b q i * total T r i) -
      (β : ℝ)⁻¹ * ∑ ω : Menu T.support, T.parameters.mass ω *
        ∑ i ∈ ω.val, (1 + Real.log (q ω i)) * r ω i := by
  rw [total_pairing,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [mul_left_comm (β : ℝ)⁻¹,← mul_sub]
  apply congrArg (T.parameters.mass ω * ·)
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {q : ℝ → RawProfile T.support} {r : RawProfile T.support} {A : Set ℝ} {t : ℝ}

theorem derivative_total (hd : ∀ ω i, i ∈ ω.val →
    HasDerivWithinAt (fun s => q s ω i) (r ω i) A t) (i : S) :
    HasDerivWithinAt (fun s => total T (q s) i) (total T r i) A t :=
  HasDerivWithinAt.fun_sum fun ω hw => (hd ω i (mem_menusFor.mp hw)).const_mul _

theorem derivative_potential (hq : Positive (q t)) (hd : ∀ ω i, i ∈ ω.val →
    HasDerivWithinAt (fun s => q s ω i) (r ω i) A t) :
    HasDerivWithinAt (fun s => potential T β b (q s)) (pairing T β b (q t) r) A t := by
  have first (i : S) :
      HasDerivWithinAt (fun s => b i * total T (q s) i +
        premium T b i * Real.log (total T (q s) i)) (marginal T b (q t) i * total T r i) A t := by
    have d := derivative_total T hd i
    exact ((d.const_mul (b i)).add ((d.log (total_pos T hq i).ne').const_mul
      (premium T b i))).congr_deriv (by unfold marginal; ring)
  have last (ω : Menu T.support) (i : S) (hi : i ∈ ω.val) :
      HasDerivWithinAt (fun s => q s ω i * Real.log (q s ω i))
        ((1 + Real.log (q t ω i)) * r ω i) A t := by
    have d := hd ω i hi
    have hn := (hq ω i hi).ne'
    exact (d.mul (d.log hn)).congr_deriv (by field_simp; ring)
  rw [pairing_eq]
  exact (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => first i).sub
    ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun ω _ =>
      (HasDerivWithinAt.fun_sum (u := ω.val) (last ω)).const_mul
        (T.parameters.mass ω)).const_mul (β : ℝ)⁻¹)

theorem pairing_shift (q r : RawProfile T.support) (c : Menu T.support → ℝ)
    (hz : ∀ ω, ∑ i ∈ ω.val, r ω i = 0) :
    pairing T β b q r = ∑ ω : Menu T.support, T.parameters.mass ω *
      ∑ i ∈ ω.val, (marginal T b q i - (β : ℝ)⁻¹ * (1 + Real.log (q ω i)) - c ω) * r ω i := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro ω _
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hz, mul_zero,sub_zero]

end CQL.Competitive
