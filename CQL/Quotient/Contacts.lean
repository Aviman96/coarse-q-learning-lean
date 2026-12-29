module

public import CQL.Quotient.SectionOrder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# An arbitrary finite window of transverse contacts

December 24, E.5, p. 102. Compactness gives a point of maximum real
coordinate among the contacts in a given time interval. If this maximum
exceeds both endpoint values, transversality isolates it in time. Its
two immediate neighbors contradict the three-crossing lemma.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.PlanarLimit

def Hits (r : ℝ) (z : ℂ) : Prop := z.im = 0 ∧ |z.re| ≤ r

private theorem next_sides {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (hd : HasDerivAt γ v t)
    (ht : (γ t).im = 0) (hv : 0 < v.im) :
    (∀ᶠ a in 𝓝[<] t, (γ a).im < 0) ∧ (∀ᶠ a in 𝓝[>] t, 0 < (γ a).im) := by
  have h : HasDerivAt (fun x => (γ x).im) v.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h
  constructor
  · filter_upwards [hl.eventually_const_lt hv, self_mem_nhdsWithin] with a ha hab
    rw [slope_def_field,ht,sub_zero] at ha
    exact (div_pos_iff.mp ha).resolve_left (fun h => (sub_neg.mpr hab).not_gt h.2) |>.1
  · filter_upwards [hr.eventually_const_lt hv, self_mem_nhdsWithin] with a ha hab
    rw [slope_def_field,ht,sub_zero] at ha
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp ha

private theorem window_compact {γ : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn γ (Icc a b))
    (r : ℝ) : IsCompact {t ∈ Icc a b | Hits r (γ t)} := by
  have him := isClosed_Icc.isClosed_eq
    (Complex.continuous_im.comp_continuousOn hc) (continuousOn_const (c := (0 : ℝ)))
  have hre := isClosed_Icc.isClosed_le
    (Complex.continuous_re.comp_continuousOn hc).abs (continuousOn_const (c := r))
  have he : {t ∈ Icc a b | Hits r (γ t)} =
      {t ∈ Icc a b | (γ t).im = 0} ∩ {t ∈ Icc a b | |(γ t).re| ≤ r} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, Hits]
    tauto
  exact isCompact_Icc.of_isClosed_subset (he.symm ▸ him.inter hre) (fun _ hx => hx.1)

/-- For an injective trajectory, the height of a transverse contact
on a horizontal segment, measured by its real coordinate, cannot
strictly exceed both a previous and a subsequent contact. -/
theorem contact_bound {γ v : ℝ → ℂ} {r a b c : ℝ}
    (hv : Continuous v) (hd : ∀ t > 0, HasDerivAt γ (v t) t)
    (hi : InjOn γ (Ioi 0)) (hr : ∀ t > 0, Hits r (γ t) → 0 < (v t).im)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h₁ : Hits r (γ a)) (h₂ : Hits r (γ b)) (h₃ : Hits r (γ c)) :
    (γ b).re ≤ max (γ a).re (γ c).re := by
  by_contra! hbad
  have hc : ContinuousOn γ (Icc a c) :=
    fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hb : b ∈ Icc a c := ⟨hab.le,hbc.le⟩
  let K := {x ∈ Icc a c | Hits r (γ x)}
  have hK : IsCompact K := window_compact hc r
  obtain ⟨t,ht,hm⟩ := hK.exists_isMaxOn ⟨b,hb,h₂⟩
    ((Complex.continuous_re.comp_continuousOn hc).mono (fun _ hx => hx.1))
  have hmax : max (γ a).re (γ c).re < (γ t).re := hbad.trans_le (hm ⟨hb,h₂⟩)
  obtain ⟨hleft,hright⟩ := max_lt_iff.mp hmax
  have hat : a < t := lt_of_le_of_ne ht.1.1 (by rintro rfl; exact (lt_irrefl _ hleft))
  have htc : t < c := lt_of_le_of_ne ht.1.2 (by rintro rfl; exact (lt_irrefl _ hright))
  have htpos := ha.trans hat
  have ht' := hr t htpos ht.2
  obtain ⟨hlo,hhi⟩ := next_sides (hd _ htpos) ht.2.1 ht'
  obtain ⟨l,hlt,hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hlo
  obtain ⟨m,htm,hn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hhi
  have hal : a ≤ l := le_of_not_gt fun h => (hl ⟨h, hat⟩).ne h₁.1
  have hmc : m ≤ c := le_of_not_gt fun h => (hn ⟨htc,h⟩).ne' h₃.1
  obtain ⟨s,hs,hprev⟩ := (hK.inter_right (isClosed_Iic (a := l))).exists_isGreatest
    ⟨a, ⟨left_mem_Icc.mpr (hat.trans htc).le,h₁⟩, hal⟩
  obtain ⟨u,hu,hnext⟩ := (hK.inter_right (isClosed_Ici (a := m))).exists_isLeast
    ⟨c, ⟨right_mem_Icc.mpr (hat.trans htc).le,h₃⟩, hmc⟩
  have hst := lt_of_le_of_lt (show s ≤ l from hs.2) hlt
  have htu := htm.trans_le (show m ≤ u from hu.2)
  have hsp := ha.trans_le hs.1.1.1
  have hup := htpos.trans htu
  have h₄ (x) (hx : x ∈ K) (hxe : x ≠ t) : (γ x).re < (γ t).re := by
    refine lt_of_le_of_ne (hm hx) (fun he => hxe ?_)
    exact hi (ha.trans_le hx.1.1) htpos (Complex.ext he (hx.2.1.trans ht.2.1.symm))
  refine no_middle_maximum hst htu hv
    (fun x hx => hd x (hsp.trans_le hx.1)) (hi.mono (fun x hx => hsp.trans_le hx.1))
    hs.1.2.1 ht.2.1 hu.1.2.1
    (next_sides (hd s hsp) hs.1.2.1 (hr s hsp hs.1.2)).2 ht'
    (next_sides (hd u hup) hu.1.2.1 (hr u hup hu.1.2)).1 ?_ ?_
    (h₄ s hs.1 hst.ne) (h₄ u hu.1 htu.ne')
  · intro x hx hz hm'
    have hmem : x ∈ K :=
      ⟨⟨hs.1.1.1.trans hx.1.le, hx.2.le.trans ht.1.2⟩, hz,
        abs_le.mpr ⟨(abs_le.mp hu.1.2.2).1.trans hm'.1, hm'.2.trans (abs_le.mp ht.2.2).2⟩⟩
    rcases le_or_gt x l with he | he
    · exact hx.1.not_ge (hprev ⟨hmem,he⟩)
    · exact (hl ⟨he,hx.2⟩).ne hz
  · intro x hx hz hm'
    have hmem : x ∈ K :=
      ⟨⟨ht.1.1.trans hx.1.le,hx.2.le.trans hu.1.1.2⟩, hz,
        abs_le.mpr ⟨(abs_le.mp hs.1.2.2).1.trans hm'.1, hm'.2.trans (abs_le.mp ht.2.2).2⟩⟩
    rcases lt_or_ge x m with he | he
    · exact (hn ⟨hx.1,he⟩).ne' hz
    · exact hx.2.not_ge (hnext ⟨hmem,he⟩)

end CQL.PlanarLimit
