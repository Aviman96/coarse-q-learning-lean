module

public import CQL.Welfare.RobustOrbit
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Enclosure of the equilibrium by a nonconstant periodic orbit

December 24, F.3, the geometric inference at lines 6296–6318.
Adapted from the independent PR 59 enclosure client at
713aebc796e9a992fe33e072683798e3fc1d3c42, with the original kept in
Audit/December/production/cycle-final/Enclosure.lean.

The field obstruction forces the equilibrium into a bounded component of
the complement of the orbit. An exterior path would translate the curve
until it contracted off the equilibrium. Clamping both coordinates keeps
the homotopy inside the open square, without creating any extra zeros. -/

@[expose] public section

noncomputable section

namespace CQL.Cycling.Robust
open Set
open scoped unitInterval

private def clamp (m x : ℝ) := max m (min (1 - m) x)

private theorem eq_of_clamp_eq {m p x : ℝ} (hl : m < p) (hr : p < 1 - m)
    (h : clamp m x = p) : x = p := by
  rcases max_eq_iff.mp h with ⟨e, _⟩ | ⟨he, _⟩
  · exact (hl.ne e).elim
  rcases min_eq_iff.mp he with ⟨e, _⟩ | ⟨he', _⟩
  · exact (hr.ne' e).elim
  exact he'

-- A continuous retraction onto a smaller closed rectangle that fixes the compact set.
private theorem clamp_exists {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hD : K ⊆ Square)
    {p : ℝ × ℝ} (hp : p ∈ K) :
    ∃ c : (ℝ × ℝ) → (ℝ × ℝ), Continuous c ∧ (∀ x, c x ∈ Square) ∧
      (∀ x ∈ K, c x = x) ∧ ∀ x, c x = p → x = p := by
  let d (x : ℝ × ℝ) := min (min x.1 (1-x.1)) (min x.2 (1-x.2))
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨p,hp⟩ hd.continuousOn
  have ha := hD hy
  have hpos : 0 < d y :=
    lt_min (lt_min ha.1.1 (sub_pos.mpr ha.1.2)) (lt_min ha.2.1 (sub_pos.mpr ha.2.2))
  let m := d y / 2
  have hm := half_pos hpos
  have hbounds (x) (hx : x ∈ K) : (m < x.1 ∧ m < 1 - x.1) ∧ (m < x.2 ∧ m < 1 - x.2) := by
    have h : m < d x := (half_lt_self hpos).trans_le (hmin hx)
    simpa only [d, lt_min_iff] using h
  obtain ⟨⟨hl, hr⟩, ⟨hl', hr'⟩⟩ := hbounds p hp
  have hclamp (x : ℝ) : clamp m x ∈ Ioo (0:ℝ) 1 :=
    ⟨hm.trans_le (le_max_left _ _),
      max_lt (by linarith) ((min_le_left _ _).trans_lt (sub_lt_self _ hm))⟩
  refine ⟨fun x => (clamp m x.1, clamp m x.2), ?_, fun _ => ⟨hclamp _, hclamp _⟩, ?_, ?_⟩
  · unfold clamp
    fun_prop
  · intro x hx
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hbounds x hx
    simp only [clamp, min_eq_right (show x.1 ≤ 1 - m by linarith),
      min_eq_right (show x.2 ≤ 1 - m by linarith), max_eq_right h₁.le, max_eq_right h₃.le]
  · intro x h
    exact Prod.ext (eq_of_clamp_eq hl (by linarith) (congrArg Prod.fst h))
      (eq_of_clamp_eq hl' (by linarith) (congrArg Prod.snd h))

/-- If the unique zero can be joined to a point outside the square while
avoiding the orbit, then one can contract the velocity through nonzero vectors. -/
private theorem impossible_path {F : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {p y : ℝ × ℝ} {P : ℝ}
    (hF : ContinuousOn F Square) (hγ : ∀ t, γ t ∈ Square)
    (hd : ∀ t, HasDerivAt γ (F (γ t)) t) (hP : 0 < P) (hper : Function.Periodic γ P)
    (hs : ∀ t h : ℝ, h ∈ Ioo 0 P → γ (t + h) ≠ γ t)
    (hp : p ∈ Square) (hu : ∀ z ∈ Square, F z = 0 → z = p)
    (hy : y ∉ Square) (g : Path y p) (hg : ∀ s, g s ∉ range γ) : False := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hK := (hper.compact_of_continuous hP.ne' hc).insert p
  obtain ⟨c, hcc, hcD, hfix, hc0⟩ := clamp_exists hK
    (insert_subset hp (range_subset_iff.mpr hγ)) (mem_insert p _)
  let a (s : I) := min (2 * s.val) 1
  let b (s : I) : I := ⟨max (2 * s.val - 1) 0, le_max_right _ _,
    max_le (by linarith [s.property.2]) zero_le_one⟩
  let z (x : I × ℝ) := p + (((1 - a x.1) • p + a x.1 • γ x.2) - g (b x.1))
  have hb : Continuous b := by unfold b; fun_prop
  have hz : Continuous z := by unfold z a; fun_prop
  let f (x : I × ℝ) := F (c (z x))
  have hf : Continuous f := hF.comp_continuous (hcc.comp hz) (fun _ => hcD _)
  have hfp (s : I) : Function.Periodic (fun t => f (s,t)) P := by
    intro t
    simp only [f, z, hper t]
  have hf0 (t : ℝ) : f (0,t) = F (c (p + (p - y))) := by
    have ha : a 0 = 0 := by norm_num [a]
    have hb0 : b 0 = 0 := by ext; norm_num [b]
    simp [f, z, ha, hb0]
  have hf1 (t : ℝ) : f (1,t) = F (γ t) := by
    have ha : a 1 = 1 := by norm_num [a]
    have hb1 : b 1 = 1 := by ext; norm_num [b]
    simp [f, z, ha, hb1, hfix _ (mem_insert_of_mem _ (mem_range_self t))]
  obtain ⟨⟨s,t⟩,he⟩ := periodic_planar_homotopy_zero hP hper hs hd
    (hF.comp_continuous hc hγ) f hf hfp hf0 hf1
  have hx : z (s,t) = p := hc0 _ (hu _ (hcD _) he)
  have h : (1 - a s) • p + a s • γ t = g (b s) := sub_eq_zero.mp (add_eq_left.mp hx)
  rcases le_total (2 * s.val) 1 with hle | hge
  · have hb0 : b s = 0 := Subtype.ext (max_eq_right (sub_nonpos.mpr hle))
    have ha : a s = 2 * s.val := min_eq_left hle
    rw [hb0, g.source, ha] at h
    exact hy (h ▸ square_convex hp (hγ t) (sub_nonneg.mpr hle)
      (by linarith [s.property.1]) (sub_add_cancel _ _))
  · have ha : a s = 1 := min_eq_right hge
    simp only [ha, sub_self, zero_smul, one_smul, zero_add] at h
    exact hg _ ⟨t,h⟩

theorem bounded_interior {F : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {T : ℝ}
    (hF : LocallyLipschitzOn Square F) (hγ : ∀ t, γ t ∈ Square)
    (hd : ∀ t, HasDerivAt γ (F (γ t)) t) (hT : 0 < T) (hper : Function.Periodic γ T)
    (hne : ∃ t s, γ t ≠ γ s) (hp : p ∈ Square) (hz : F p = 0)
    (hu : ∀ z ∈ Square, F z = 0 → z = p) :
    p ∈ connectedComponentIn (range γ)ᶜ p ∧
    connectedComponentIn (range γ)ᶜ p ⊆ Square ∧
    Bornology.IsBounded (connectedComponentIn (range γ)ᶜ p) := by
  obtain ⟨hv, P, hP, hper', hs⟩ := periodic_solution_regular hF hγ hd hT hper hne
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have ho : IsOpen (connectedComponentIn (range γ)ᶜ p) :=
    (hper.compact_of_continuous hT.ne' hc).isClosed.isOpen_compl.connectedComponentIn
  have hp' : p ∈ (range γ)ᶜ := fun ⟨t, h⟩ => hv t ((congrArg F h).trans hz)
  have hpath := ho.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hp')
  have hsub : connectedComponentIn (range γ)ᶜ p ⊆ Square := by
    intro y hy
    by_contra h
    obtain ⟨g,hg⟩ := hpath.joinedIn y hy p (mem_connectedComponentIn hp')
    exact impossible_path hF.continuousOn hγ hd hP hper' hs hp hu h g
      (fun t => connectedComponentIn_subset _ _ (hg t))
  exact ⟨mem_connectedComponentIn hp', hsub,
    ((Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)).subset hsub⟩

-- No extra compactness or planar membership premise is needed for an actual joint cycle.
theorem projected_enclosure {θ : Θ} {β : Sensitivity} {K : Set Joint} {V : Valuation Classes}
    (hper : PeriodicLimit θ β K) (hv : IsSVE θ.tree β V)
    (hu : ∀ V', IsSVE θ.tree β V' → V' = V) :
    let U := connectedComponentIn (θ.project '' K)ᶜ (shares β V)
    shares β V ∈ U ∧ U ⊆ Square ∧ Bornology.IsBounded U := by
  obtain ⟨γ,T,hT,hγ,ht,hne,rfl⟩ := hper
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t =>
    ((hγ.2 t (mem_univ t)).hasDerivAt Filter.univ_mem).continuousAt
  have hK : HasCompactJointOrbits θ.tree β (range γ) := by
    refine ⟨ht.compact_of_continuous hT.ne' hc, ?_⟩
    rintro _ ⟨t,rfl⟩
    refine ⟨fun s => γ (s+t), by simp, fun _ => mem_range_self _, fun _ _ => hγ.1 (mem_univ _),
      fun s _ => ?_⟩
    exact (((hγ.2 (s+t) (mem_univ _)).hasDerivAt Filter.univ_mem).comp_add_const s t).hasDerivWithinAt
  have hne' : ∃ t s, (θ.project ∘ γ) t ≠ (θ.project ∘ γ) s := by
    obtain ⟨t,s,hts⟩ := hne
    exact ⟨t,s, fun h => hts (θ.project_injOn hK (mem_range_self t) (mem_range_self s) h)⟩
  have h := bounded_interior (γ := θ.project ∘ γ) (θ.field_lipschitz β)
    (fun s => θ.project_mem hK (mem_range_self s))
    (θ.field_deriv hK hγ (fun s => mem_range_self s)) hT
    (fun s => congrArg θ.project (ht s)) hne' (shares_mem β V)
    (θ.zero_of_sve hv) (fun _ _ hz => θ.eq_shares_of_zero hu hz)
  rw [range_comp] at h
  exact h

end CQL.Cycling.Robust
