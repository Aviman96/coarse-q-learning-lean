module

public import CQL.NestedDisks.Enclosure

/-!
# A common compact source neighborhood

December 24, E.6, lines 5791–5794 and 5807–5810. A small closed sublevel
of the repeller quadratic form is convex. Every noncentral point there has
strictly positive derivative of the form. Any positive-duration segment
ending in the closed sublevel starts in its interior. In particular all
cycles avoid an open neighborhood of the entire closed sublevel.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

variable {F : Plane → Plane} {D : Set Plane} {e x y : Plane} {t a : ℝ}

def sublevel (R : PlanarSource.Repeller F e) (a : ℝ) :=
  {z | R.P.value (z-e) ≤ a}

variable (R : PlanarSource.Repeller F e)

private theorem value_convex (u v : Plane) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : c + d = 1) :
    R.P.value (c • u + d • v) ≤ c * R.P.value u + d * R.P.value v := by
  have he : R.P.value (c • u + d • v) + (c*d) * R.P.value (u-v) =
      c * R.P.value u + d * R.P.value v := by
    rw [show d = 1-c by linarith]
    have h₁ (r : ℝ) (w : Plane) : (r • w).1 = r * w.1 := rfl
    have h₂ (r : ℝ) (w : Plane) : (r • w).2 = r * w.2 := rfl
    simp only [PlanarSource.Form.value,Escape.energy,map_add,map_smul,map_sub,Prod.fst_add,
      Prod.snd_add,h₁,h₂,Prod.fst_sub,Prod.snd_sub]
    ring
  have hnn := (mul_nonneg R.P.det_pos.le (sq_nonneg ‖u-v‖)).trans (R.P.lower (u-v))
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc hd) hnn)).trans_eq he

theorem sublevel_convex (a : ℝ) : Convex ℝ (sublevel R a) := by
  intro u hu v hv c d hc hd hs
  have he : c • u + d • v - e = c • (u-e) + d • (v-e) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hs,one_smul]
  change R.P.value (c • u + d • v - e) ≤ a
  rw [he]
  refine (value_convex R _ _ _ _ hc hd hs).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hc) (mul_le_mul_of_nonneg_left hv hd)).trans_eq
    (by rw [← add_mul,hs,one_mul])

theorem sublevel_interior (hx : R.P.value (x-e) < a) : x ∈ interior (sublevel R a) := by
  have ho : IsOpen {z | R.P.value (z-e) < a} :=
    isOpen_lt (R.P.continuous_value.comp (continuous_id.sub continuous_const)) continuous_const
  have h : {z | R.P.value (z-e) < a} ⊆ sublevel R a :=
    fun z hz => (show R.P.value (z-e) < a from hz).le
  exact interior_maximal h ho hx

/-- Exclusion of re-entry holds for every finite segment in the domain.
It includes the boundary of the sublevel. -/
theorem sublevel_backward (ha : 0 < a) (ha' : a < R.ε)
    (ht : 0 < t) (h : Reaches D F x t y) (hy : y ∈ sublevel R a) :
    x ∈ interior (sublevel R a) := by
  obtain ⟨f,rfl,rfl,_,hf⟩ := h
  rw [uIcc_of_le ht.le] at hf
  have hh := R.backward_bound ht.le hf (lt_of_le_of_lt hy ha')
  rw [sub_zero] at hh
  apply sublevel_interior
  by_contra! hge
  have he : 1 < Real.exp (R.P.rate*t) := Real.one_lt_exp_iff.mpr (mul_pos R.P.rate_pos ht)
  exact (lt_mul_of_one_lt_left (ha.trans_le hge) he).not_ge (hh.trans (le_trans hy hge))

theorem sublevel_outward (ha' : a < R.ε)
    (hx : x ∈ sublevel R a) (hn : x ≠ e) :
    0 < R.P.slope (x-e) (F x) :=
  (mul_pos R.P.rate_pos (R.P.value_pos (sub_ne_zero.mpr hn))).trans_le
    (R.expands x (le_trans hx ha'.le))

/-- The nonstationary path eventually leaves, without any precompactness
hypothesis on the remainder of the path. -/
theorem sublevel_exit (ha' : a < R.ε) {γ : ℝ → Plane}
    (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0)) (hn : γ 0 ≠ e) :
    ∀ᶠ t in atTop, γ t ∉ sublevel R a :=
  (R.eventual_exit hγ hn).mono fun _ ht hx => ha'.not_ge (ht.trans hx)

theorem sublevel_no_return (ha' : a < R.ε)
    (hx : x ∈ sublevel R a) (hr : x ∈ returning D F) : x = e := by
  obtain ⟨p,hp,f,h₀,h₁,_,hd⟩ := hr
  rw [uIcc_of_le hp.le] at hd
  have he : R.P.value (f p-e) < R.ε := by rw [h₁]; exact lt_of_le_of_lt hx ha'
  have hg := R.backward_bound hp.le hd he
  rw [h₀,h₁,sub_zero] at hg
  by_contra hn
  have hq : 1 < Real.exp (R.P.rate*p) := Real.one_lt_exp_iff.mpr (mul_pos R.P.rate_pos hp)
  exact (lt_mul_of_one_lt_left (R.P.value_pos (sub_ne_zero.mpr hn)) hq).not_ge hg

theorem sublevel_inside (H : SourceField D F e) (ha : 0 < a) (ha' : a < R.ε)
    (A : Cycle D F) : sublevel R a ⊆ A.inner := by
  have hn : ∀ z ∈ sublevel R a, z ∉ A.orbit := by
    intro z hz h
    obtain ⟨hr,hm⟩ := A.moving H.analytic h
    exact hm (by rw [sublevel_no_return R ha' hz hr,H.zero])
  exact A.inside_of_connected (sublevel_convex R a).isPreconnected hn
    (by change R.P.value (e-e) ≤ a; simpa using ha.le) (A.encloses H)

/-- Both levels are fixed before the choice of orbit. Thus even a limiting
boundary cannot reach the closed neighborhood. -/
theorem source_region (H : SourceField D F e) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R.ε ∧
      e ∈ interior (sublevel R a) ∧ IsCompact (sublevel R a) ∧
      Convex ℝ (sublevel R a) ∧ sublevel R a ⊆ interior (sublevel R b) ∧
      sublevel R b ⊆ D ∧ ∀ A : Cycle D F, sublevel R b ⊆ A.inner := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (H.domain.mem_nhds H.point)
  let b := min (R.ε/2) (R.P.d*(r/2)^2)
  have hp : 0 < b :=
    lt_min (half_pos R.pos) (mul_pos R.P.det_pos (sq_pos_of_pos (half_pos hr)))
  have he : b < R.ε := (min_le_left _ _).trans_lt (half_lt_self R.pos)
  have hs : sublevel R b ⊆ Metric.closedBall e (r/2) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (half_pos hr).le).mp
      (le_of_mul_le_mul_left ((R.P.lower _).trans (le_trans hz (min_le_right _ _))) R.P.det_pos)
  have hi : sublevel R (b/2) ⊆ interior (sublevel R b) :=
    fun _ hz => sublevel_interior R (lt_of_le_of_lt hz (half_lt_self hp))
  have hc : IsClosed (sublevel R (b/2)) :=
    isClosed_le (R.P.continuous_value.comp (continuous_id.sub continuous_const)) continuous_const
  exact ⟨b/2,b,half_pos hp,half_lt_self hp,he,
    sublevel_interior R (by simpa using half_pos hp),
    (isCompact_closedBall _ _).of_isClosed_subset hc (hi.trans (interior_subset.trans hs)),
    sublevel_convex R _,hi,hs.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hb),
    sublevel_inside R H hp he⟩

end CQL.NestedDisks
