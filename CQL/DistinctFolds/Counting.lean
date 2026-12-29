module

public import CQL.DistinctFolds.Differential
public import CQL.Direct.AllFibers
public import CQL.Equilibrium.ContinuationFiber
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting on the two sides of a fold

December 24, lines 3117–3121. Isolate every regular solution and the
unique singular one by pairwise disjoint neighborhoods. Upper
hemicontinuity excludes any other solutions in a common window.
The sign used below is that of the actual augmented Jacobian,
whose reciprocal is the second derivative in the Cramer chart.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Set Filter Folds Direct Regularity
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
    {β : Sensitivity} {v : Valuation S}

/-- The equilibrium count near a level containing a single fold and otherwise
regular equilibria. J orients the two sides. -/
theorem one_fold (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) (hj : simple T β v)
    (hr : ∀ p ∈ sveSet T β, p ≠ v → RegularAt T β p) :
    let J := foldJacobian (equation T) (v,(β:ℝ))
    ∀ᶠ γ : Sensitivity in 𝓝 β,
      (J * ((γ : ℝ) - (β : ℝ)) < 0 →
        (sveSet T γ).ncard + 1 = (sveSet T β).ncard) ∧
      (0 < J * ((γ : ℝ) - (β : ℝ)) →
        (sveSet T γ).ncard = (sveSet T β).ncard + 1) := by
  classical
  let B := sveSet T β \ {v}
  have hb : B.Finite := (finite_all_fibers T β).sdiff
  obtain ⟨W,hw,hd⟩ := (finite_all_fibers T β).t2_separation
  have hdet := not_ne_iff.mp (mt (state_regular T β v).mp hs)
  obtain ⟨g,x,c⟩ := exists_cramer_chart (analytic_equation T (v,(β:ℝ)))
    ((equation_iff _ _ _).mpr hv) hdet (foldJacobian_ne_zero_iff.mp hj)
  have h := c.hasPair (analytic_equation T _) hdet
  obtain ⟨U,hu,hs,hpair⟩ := h (W v) ((hw v).2.mem_nhds (hw v).1)
  have step (p) (hp : p ∈ B) :
      ∃ V ∈ 𝓝 p, V ⊆ W p ∧ ∀ᶠ γ : Sensitivity in 𝓝 β, (V ∩ sveSet T γ).ncard = 1 := by
    obtain ⟨g,hg,ha,O,ho,hm,hc⟩ := analytic_continuation T β hp.1 (hr p hp.1 hp.2)
    refine ⟨W p ∩ O,inter_mem ((hw p).2.mem_nhds (hw p).1) (ho.mem_nhds hm),
      inter_subset_left,?_⟩
    have hh : ∀ᶠ γ : Sensitivity in 𝓝 β, g (γ : ℝ) ∈ W p :=
      (ha.continuousAt.tendsto.comp (NNReal.continuous_coe.tendsto β)).eventually
        ((hw p).2.mem_nhds (hg.symm ▸ (hw p).1))
    filter_upwards [hh,hc] with γ hγ h'
    rw [inter_assoc,h'.2.1,inter_singleton_of_mem hγ,ncard_singleton]
  choose! V hV hvw hcount using step
  let A := U ∪ ⋃ p ∈ B, V p
  have ha : sveSet T β ⊆ interior A := by
    intro p hp
    rw [mem_interior_iff_mem_nhds]
    by_cases h : p = v
    · subst p
      exact mem_of_superset hu subset_union_left
    exact mem_of_superset (hV p ⟨hp,h⟩) fun _ hx =>
      Or.inr (mem_iUnion₂.mpr ⟨p,⟨hp,h⟩,hx⟩)
  have cover := (upperHemicontinuous_sveSet T).forall_isOpen β _ isOpen_interior ha
  have total : ∀ᶠ γ : Sensitivity in 𝓝 β, (sveSet T γ).ncard =
      (U ∩ sveSet T γ).ncard + B.ncard := by
    filter_upwards [cover,(eventually_all_finite hb).mpr hcount] with γ hc hn
    have hf := finite_all_fibers T γ
    let T' (p : Valuation S) := V p ∩ sveSet T γ
    have fin (p) (_ : p ∈ B) : (T' p).Finite := hf.subset inter_subset_right
    have sep : B.PairwiseDisjoint T' := fun p hp q hq hne =>
      (hd hp.1 hq.1 hne).mono (inter_subset_left.trans (hvw p hp))
        (inter_subset_left.trans (hvw q hq))
    have dis : Disjoint (U ∩ sveSet T γ) (⋃ p ∈ B, T' p) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hx'
      exact disjoint_left.mp (hd hp.1 hv (show p ≠ v from hp.2)) (hvw p hp hx'.1) (hs hx.1)
    have eq : sveSet T γ = (U ∩ sveSet T γ) ∪ ⋃ p ∈ B, T' p := by
      refine Subset.antisymm ?_ (union_subset inter_subset_right
        (iUnion₂_subset fun _ _ => inter_subset_right))
      intro x hx
      rcases interior_subset (hc hx) with hx' | hx'
      · exact Or.inl ⟨hx',hx⟩
      obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hx'
      exact Or.inr (mem_iUnion₂.mpr ⟨p,hp,hx',hx⟩)
    have sf : (⋃ p ∈ B, T' p).Finite := hf.subset (iUnion₂_subset fun _ _ => inter_subset_right)
    conv_lhs => rw [eq]
    rw [ncard_union_eq dis (hf.subset inter_subset_right) sf,hb.ncard_biUnion fin sep,
      finsum_mem_eq_finite_toFinset_sum _ hb,ncard_eq_toFinset_card B hb]
    have hc' : (∑ p ∈ hb.toFinset, (T' p).ncard) = ∑ _p ∈ hb.toFinset, 1 :=
      Finset.sum_congr rfl fun p hp => hn p (hb.mem_toFinset.mp hp)
    rw [hc']
    simp
  have center : U ∩ sveSet T β = {v} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem_of_mem_nhds hu,hv⟩)
    intro x hx
    by_contra hn
    exact disjoint_left.mp (hd hx.2 hv (show x ≠ v from hn)) (hw x).1 (hs hx.1)
  have hc := total.self_of_nhds
  rw [center,ncard_singleton] at hc
  filter_upwards [total,(NNReal.continuous_coe.tendsto β).eventually hpair] with γ hn hγ
  constructor
  · intro hm
    have he : U ∩ sveSet T γ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu',hv'⟩
      exact hγ.1 hm u hu' ((equation_iff _ _ _).mpr hv')
    rw [hn,he,ncard_empty,hc]
    omega
  · intro hm
    obtain ⟨u,hu',w,hw,hne,_,_,huw⟩ := hγ.2 hm
    have he : U ∩ sveSet T γ = {u,w} := by
      ext y
      constructor
      · rintro ⟨hy,hv'⟩
        exact (huw y hy).mp ((equation_iff _ _ _).mpr hv')
      rintro (hy | hy)
      · subst y
        exact ⟨hu',(equation_iff _ _ _).mp ((huw u hu').mpr (.inl rfl))⟩
      rw [mem_singleton_iff] at hy
      subst y
      exact ⟨hw,(equation_iff _ _ _).mp ((huw w hw).mpr (.inr rfl))⟩
    rw [hn,he,ncard_pair hne,hc]
    omega

/-- The active factor has a simple jump. The remaining factors have
constant positive odd cardinalities across a common neighborhood. -/
theorem multiplicity {I : Type*} [Fintype I] [DecidableEq I] {β : Sensitivity}
    (j : I) (J : ℝ) (N : I → Sensitivity → ℕ) (n : Sensitivity → ℕ)
    (prod : ∀ b, n b = ∏ i, N i b)
    (a : 0 < N j β) (hJ : J ≠ 0)
    (others : ∀ i, i ≠ j → Odd (N i β) ∧ ∀ᶠ γ in 𝓝 β, N i γ = N i β)
    (step : ∀ᶠ γ : Sensitivity in 𝓝 β,
      (J * ((γ : ℝ) - (β : ℝ)) < 0 → N j γ + 1 = N j β) ∧
      (0 < J * ((γ : ℝ) - (β : ℝ)) → N j γ = N j β + 1)) :
    let M := ∏ i ∈ Finset.univ.erase j, N i β
    Odd M ∧ 0 < M ∧ ∃ left right : ℕ,
      (∀ᶠ γ in 𝓝[<] β, n γ = left) ∧
      (∀ᶠ γ in 𝓝[>] β, n γ = right) ∧
      left + right = 2 * n β ∧
      ((0 < J ∧ right = left + 2*M) ∨ (J < 0 ∧ left = right + 2*M)) := by
  let s := Finset.univ.erase j
  let M := ∏ i ∈ s, N i β
  have ho : Odd M := by
    refine Finset.prod_induction (fun i => N i β) Odd (fun _ _ h k => h.mul k) odd_one ?_
    exact fun i hi => (others i (Finset.mem_erase.mp hi).1).1
  have pos : 0 < M := by
    obtain ⟨k,hk⟩ := ho
    omega
  refine ⟨ho,pos,?_⟩
  have he : ∀ᶠ γ in 𝓝 β, ∀ i ∈ s, N i γ = N i β :=
    (eventually_all_finite (s.finite_toSet)).mpr fun i hi =>
      (others i (Finset.mem_erase.mp hi).1).2
  have hm : ∀ᶠ γ in 𝓝 β, n γ = N j γ * M := by
    filter_upwards [he] with γ h
    rw [prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact congrArg (N j γ * ·) (Finset.prod_congr rfl h)
  let l := (N j β - 1) * M
  let r := (N j β + 1) * M
  have sum : l+r = 2 * n β := by
    change (N j β - 1)*M + (N j β + 1)*M = _
    rw [hm.self_of_nhds,← add_mul,← mul_assoc]
    exact congrArg (· * M) (by omega)
  have diff : r = l+2*M := by
    change (N j β + 1)*M = (N j β - 1)*M + 2*M
    rw [← add_mul]
    exact congrArg (· * M) (by omega)
  have both : ∀ᶠ γ : Sensitivity in 𝓝 β,
      (J * ((γ : ℝ) - (β : ℝ)) < 0 → n γ = l) ∧
      (0 < J * ((γ : ℝ) - (β : ℝ)) → n γ = r) := by
    filter_upwards [step,hm] with γ hs h
    constructor
    · intro e
      have hh := hs.1 e
      rw [h]
      exact congrArg (· * M) (by omega : N j γ = N j β - 1)
    · intro e
      rw [h,hs.2 e]
  rcases hJ.lt_or_gt with hj|hj
  · refine ⟨r,l,?_,?_,(add_comm _ _).trans sum,Or.inr ⟨hj,diff⟩⟩
    · filter_upwards [self_mem_nhdsWithin,both.filter_mono nhdsWithin_le_nhds] with γ hg ht
      exact ht.2 (mul_pos_of_neg_of_neg hj (sub_neg.mpr (show (γ:ℝ) < (β:ℝ) from hg)))
    · filter_upwards [self_mem_nhdsWithin,both.filter_mono nhdsWithin_le_nhds] with γ hg ht
      exact ht.1 (mul_neg_of_neg_of_pos hj (sub_pos.mpr (show (β:ℝ) < (γ:ℝ) from hg)))
  · refine ⟨l,r,?_,?_,sum,Or.inl ⟨hj,diff⟩⟩
    · filter_upwards [self_mem_nhdsWithin,both.filter_mono nhdsWithin_le_nhds] with γ hg ht
      exact ht.1 (mul_neg_of_pos_of_neg hj (sub_neg.mpr (show (γ:ℝ) < (β:ℝ) from hg)))
    · filter_upwards [self_mem_nhdsWithin,both.filter_mono nhdsWithin_le_nhds] with γ hg ht
      exact ht.2 (mul_pos hj (sub_pos.mpr (show (β:ℝ) < (γ:ℝ) from hg)))

end CQL.DistinctFolds
