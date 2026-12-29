module

public import CQL.Saddle.RealProduct

/-!
# A single distinguished root in each enumeration

The chosen index need not depend continuously on the matrix.
The product of the other roots has a real part of fixed sign
on a neighborhood of each enumeration.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter Polynomial
open scoped Topology ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

def NearCenter (r s : Multiset ℂ) : Prop :=
  ∃ (z : ℂ) (w : Multiset ℂ), s = z ::ₘ w ∧ HyperbolicSpectrum w ∧
    unstableRootCount w = unstableRootCount r ∧ 0 < w.prod.re * (r.erase 0).prod.re

def rest (i : I) (u : I → ℂ) : Multiset ℂ := (Finset.univ.erase i).val.map u

theorem univ_split (i : I) (u : I → ℂ) :
    Finset.univ.val.map u = u i ::ₘ rest i u := by
  have he : i ::ₘ (Finset.univ.erase i).val = (Finset.univ : Finset I).val :=
    Multiset.cons_erase (Finset.mem_univ i)
  rw [← he,Multiset.map_cons,rest]

theorem rest_product (i : I) : Continuous (fun u : I → ℂ => (rest i u).prod.re) := by
  have h : Continuous (fun u : I → ℂ => ∏ j ∈ Finset.univ.erase i, u j) := by fun_prop
  exact Complex.continuous_re.comp h

theorem unstable_cons (z : ℂ) (w : Multiset ℂ) :
    unstableRootCount (z ::ₘ w) = unstableRootCount w + if 0 < z.re then 1 else 0 := by
  by_cases h : 0 < z.re <;> simp [unstableRootCount,h]

theorem erased_spectrum {r : Multiset ℂ} (h : SimpleCenter r) :
    HyperbolicSpectrum (r.erase 0) := by
  intro z hz h0
  have e := h.2 z (Multiset.mem_of_mem_erase hz) h0
  exact erased_nonzero h (e ▸ hz)

theorem rest_dimensions (i : I) (u : I → ℂ) (hh : HyperbolicSpectrum (rest i u)) :
    ∀ᶠ v in 𝓝 u, HyperbolicSpectrum (rest i v) ∧
      unstableRootCount (rest i v) = unstableRootCount (rest i u) := by
  let s := (Finset.univ.erase i).val
  have hs (j : I) : ∀ᶠ v in 𝓝 u, j ∈ s →
      (v j).re ≠ 0 ∧ (0 < (v j).re ↔ 0 < (u j).re) := by
    by_cases hj : j ∈ s
    · have hne := hh (u j) (Multiset.mem_map.mpr ⟨j,hj,rfl⟩)
      have hc : Continuous (fun v : I → ℂ => (v j).re) :=
        Complex.continuous_re.comp (continuous_apply j)
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [(hc.tendsto u).eventually (eventually_lt_nhds h)] with v hv _
        exact ⟨hv.ne,iff_of_false hv.not_gt h.not_gt⟩
      filter_upwards [(hc.tendsto u).eventually (eventually_gt_nhds h)] with v hv _
      exact ⟨hv.ne',iff_of_true hv h⟩
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [eventually_all.mpr hs] with v hv
  constructor
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hz
    exact (hv j hj).1
  simp only [unstableRootCount,rest,Multiset.filter_map,Multiset.card_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun j hj => (hv j hj).2)

theorem enumeration_near {r : Multiset ℂ} (h : SimpleCenter r)
    (hp : (r.erase 0).prod.re ≠ 0) {u : I → ℂ} (hu : r = Finset.univ.val.map u) :
    ∀ᶠ v in 𝓝 u, NearCenter r (Finset.univ.val.map v) := by
  have hm : 0 ∈ r := by
    by_contra hn
    exact one_ne_zero (h.1.symm.trans (Multiset.count_eq_zero.mpr hn))
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp (hu ▸ hm)
  have he : r = 0 ::ₘ rest i u := by rw [hu,univ_split i u,hi]
  have hw : r.erase 0 = rest i u := by rw [he,Multiset.erase_cons_head]
  have hc : Continuous (fun v : I → ℂ => (rest i v).prod.re * (r.erase 0).prod.re) :=
    (rest_product i).mul continuous_const
  have hs : 0 < (rest i u).prod.re * (r.erase 0).prod.re := by
    rw [← hw]
    exact mul_self_pos.mpr hp
  filter_upwards [(hc.tendsto u).eventually (eventually_gt_nhds hs),
    rest_dimensions i u (hw ▸ erased_spectrum h)] with v hv hd
  refine ⟨v i,rest i v,univ_split i v,hd.1,hd.2.trans ?_,hv⟩
  rw [he,unstable_cons]
  simp

end CQL.Saddle
