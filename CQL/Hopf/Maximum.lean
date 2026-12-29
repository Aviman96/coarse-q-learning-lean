module

public import CQL.Hopf.Tangency
public import CQL.Hopf.Window
public import CQL.Hopf.Orbit
import Mathlib.Tactic.Linarith

/-! # Every small nonconstant periodic orbit has a positive radial contact -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric
open scoped Topology

def Fits (d : ℝ) (p : Pair) : Prop := ∀ n ∈ unit, magnitude 1 p < shape n d

def samples (d : ℝ) (K : Set Pair) : Set X :=
  (unit ×ˢ Icc 0 d) ∩ (fun x => point 1 x.1 x.2) ⁻¹' K

variable {d δ u : ℝ} {β : Sensitivity} {p : ℝ → Pair} {n : Pair}

theorem compact_samples {K : Set Pair} (hK : IsCompact K) : IsCompact (samples d K) := by
  have hc : Continuous (fun x : X => point 1 x.1 x.2) :=
    QR_smooth.continuous.comp (f := fun x => (x,1)) (by fun_prop)
  exact (compact_unit.prod isCompact_Icc).inter_right (hK.isClosed.preimage hc)

theorem Window.uniform_ball (h : Window d δ) : ∃ r > (0:ℝ),
    ball center r ⊆ square ∧ ∀ z ∈ ball center r, Fits d z := by
  have hh : ∀ᶠ z in 𝓝 center, Fits d z := by
    unfold Fits
    apply PlanarReturn.compact_test compact_unit
    intro n hn
    rw [← nhds_prod_eq]
    have hp : magnitude 1 center < shape n d := by
      rw [zero_radius_iff.mpr rfl]
      exact ((h.regular d ⟨h.amplitude,le_rfl⟩).at_one hn).1
    have hc : ContinuousAt (fun x : Pair × Pair => shape x.1 d) (n,center) :=
      (continuous_radius 1 d).continuousAt.comp continuous_fst.continuousAt
    exact ((continuous_magnitude 1).continuousAt.comp continuous_snd.continuousAt).eventually_lt hc hp
  have hm : square ∈ 𝓝 center :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (by norm_num [center,square])
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hm hh)
  exact ⟨r,hr,fun _ hz => (hsub hz).1,fun _ hz => (hsub hz).2⟩

theorem Window.represent (h : Window d δ) {z : Pair} (hz : Fits d z)
    (hp : 0 < magnitude 1 z) :
    ∃ r ∈ Ioc 0 d, shape (normal 1 z) r = magnitude 1 z ∧ point 1 (normal 1 z) r = z := by
  have hc : Continuous (shape (normal 1 z)) :=
    continuous_iff_continuousAt.mpr fun x => (radius_partial 1 _ x).continuousAt
  have hi : shape (normal 1 z) 0 = 0 := by simp [shape,radius]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc h.amplitude.le hc.continuousOn
    ⟨hi.trans_le hp.le,(hz _ (normal_unit hp)).le⟩
  have hp' : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact hp.ne (hi.symm.trans he))
  refine ⟨r,⟨hp',hr.2⟩,he,?_⟩
  change toPlane 1 (shape (normal 1 z) r • normal 1 z) = z
  rw [he,normal,smul_inv_smul₀ hp.ne',plane_one]

theorem Window.positive_max (h : Window d δ) (hp : PeriodicOrbit β p)
    (hf : ∀ t, Fits d (p t)) :
    ∃ x ∈ samples d (range p), 0 < x.2 ∧ IsMaxOn Prod.snd (samples d (range p)) x := by
  have hn : ∃ t, p t ≠ center := by
    obtain ⟨t,ht⟩ := hp.varies
    by_cases h0 : p 0 = center
    · exact ⟨t,by rwa [← h0]⟩
    · exact ⟨0,h0⟩
  obtain ⟨t,ht⟩ := hn
  have hm : 0 < magnitude 1 (p t) :=
    (sqrt_nonneg _).lt_of_ne (Ne.symm (mt zero_radius_iff.mp ht))
  obtain ⟨u,hu,_,he⟩ := h.represent (hf t) hm
  have hx : (normal 1 (p t),u) ∈ samples d (range p) :=
    ⟨⟨normal_unit hm,Ioc_subset_Icc_self hu⟩,t,he.symm⟩
  obtain ⟨x,hx',hmax⟩ := (compact_samples hp.compact).exists_isMaxOn ⟨_,hx⟩
    continuous_snd.continuousOn
  exact ⟨x,hx',hu.1.trans_le (hmax hx),hmax⟩

theorem Window.contact (h : Window d δ) (hp : PeriodicOrbit β p) (hf : ∀ t, Fits d (p t)) :
    ∃ n ∈ unit, ∃ u ∈ Ioc 0 d, point 1 n u ∈ range p ∧ test n u (β:ℝ) = 0 := by
  obtain ⟨⟨n,u⟩,⟨⟨hn,hu⟩,ht⟩,hpos,hmax⟩ := h.positive_max hp hf
  have hu' : u ∈ Ioc 0 d := ⟨hpos,hu.2⟩
  obtain ⟨t,he⟩ := ht
  change p t = point 1 n u at he
  refine ⟨n,hn,u,hu',⟨_,he⟩,?_⟩
  have hr := ((h.regular u hu').at_one hn).1
  obtain ⟨hm,hN⟩ := point_coordinates hn hr
  rw [← he] at hm hN
  have ht' : 0 < magnitude 1 (p t) := hr.trans_eq hm.symm
  have hl : IsLocalMax (difference u ∘ p) t := by
    change ∀ᶠ q in 𝓝 t, difference u (p q) ≤ difference u (p t)
    filter_upwards [((continuous_magnitude 1).comp hp.continuous).continuousAt
      (lt_mem_nhds ht')] with q hq
    have hq' : 0 < magnitude 1 (p q) := hq
    obtain ⟨v,hv,hv',hev⟩ := h.represent (hf q) hq'
    have hmem : (normal 1 (p q),v) ∈ samples d (range p) :=
      ⟨⟨normal_unit hq',Ioc_subset_Icc_self hv⟩,q,hev.symm⟩
    have hle := (h.shape_mono (normal_unit hq')).monotoneOn
      (Ioc_subset_Icc_self hv) hu (hmax hmem)
    rw [difference,difference,hm,hN,sub_self,sub_nonpos,← hv']
    exact hle
  exact hl.hasDerivAt_eq_zero (test_contact (hp.deriv t) he hn hu'.1 hr)

end CQL.Cycling.Hopf
