module

public import CQL.SparseBox.Quadratic
public import CQL.SparseBox.Dilation

/-!
# Persistence of a sparse system under joint parameter changes

Appendix B.1 of the December 24 manuscript, physical pages 66–67, lines
3230–3256. At each fixed box the strict sign requirements persist by
compactness. Apply the continuous existence theorem to every nearby parameter.
The parameter space can carry the relative topology of the admissible data.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.SparseBox

variable {P : Type*} [TopologicalSpace P] {p₀ : P} {a b : ℝ}
  {T : P → ℝ → ℝ → ℝ → ℝ} {X Y : P → ℝ → ℝ → ℝ}

private theorem mem_box {t x y : ℝ} :
    (t,x,y) ∈ Icc (-a,-b,-b) (a,b,b) ↔ |t| ≤ a ∧ |x| ≤ b ∧ |y| ≤ b := by
  simp only [mem_Icc, Prod.mk_le_mk, abs_le]
  tauto

/-- The box may be chosen before the neighborhood of the parameter. In
particular, the end-face zeros of the perturbed equations need not be
selected continuously or individually followed. -/
theorem eventually_signs
    (hT : Continuous (fun z : P × ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hX : Continuous (fun z : P × ℝ × ℝ => X z.1 z.2.1 z.2.2))
    (hY : Continuous (fun z : P × ℝ × ℝ => Y z.1 z.2.1 z.2.2))
    (h : Signs a b (T p₀) (X p₀) (Y p₀)) :
    ∀ᶠ p in 𝓝 p₀, Signs a b (T p) (X p) (Y p) := by
  let B := Icc (-a,-b,-b) (a,b,b)
  let S := B ∩ {z | |z.2.1| = b ∨ |z.2.2| = b}
  let E := B ∩ {z | |z.1| = a}
  have cs : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_eq continuous_snd.fst.abs continuous_const).union
      (isClosed_eq continuous_snd.snd.abs continuous_const))
  have ce : IsCompact E :=
    isCompact_Icc.inter_right (isClosed_eq continuous_fst.abs continuous_const)
  have low : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ S, T p z.1 z.2.1 z.2.2 < 0 := by
    apply cs.eventually_forall_of_forall_eventually
    rintro ⟨t,x,y⟩ ⟨hz,he⟩
    obtain ⟨ht,hx,hy⟩ := mem_box.mp hz
    exact hT.continuousAt.eventually_lt continuousAt_const (h.lateral _ _ _ ht hx hy he)
  have high : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ E,
      X p z.1 z.2.1 = 0 → Y p z.1 z.2.2 = 0 → 0 < T p z.1 z.2.1 z.2.2 := by
    apply ce.eventually_forall_of_forall_eventually
    rintro ⟨t,x,y⟩ ⟨hz,he⟩
    obtain ⟨_,hx,hy⟩ := mem_box.mp hz
    by_cases ex : X p₀ t x = 0
    · by_cases ey : Y p₀ t y = 0
      · exact (continuousAt_const.eventually_lt hT.continuousAt
          (h.ends _ _ _ he hx hy ex ey)).mono (fun _ hp _ _ => hp)
      · have cy : Continuous (fun z : P × ℝ × ℝ × ℝ => Y z.1 z.2.1 z.2.2.2) :=
          hY.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.snd))
        exact ((cy.continuousAt.ne_iff_eventually_ne continuousAt_const).mp ey).mono
          (fun _ hn _ hy' => (hn hy').elim)
    · have cx : Continuous (fun z : P × ℝ × ℝ × ℝ => X z.1 z.2.1 z.2.2.1) :=
        hX.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst))
      exact ((cx.continuousAt.ne_iff_eventually_ne continuousAt_const).mp ex).mono
        (fun _ hn hx' => (hn hx').elim)
  have cx (t x) : Continuous (fun p => X p t x) :=
    hX.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have cy (t y) : Continuous (fun p => Y p t y) :=
    hY.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  filter_upwards [low, high,
    continuousAt_const.eventually_lt (cx a (-b)).continuousAt h.xLower,
    (cx a b).continuousAt.eventually_lt continuousAt_const h.xUpper,
    continuousAt_const.eventually_lt (cy a (-b)).continuousAt h.yLower,
    (cy a b).continuousAt.eventually_lt continuousAt_const h.yUpper,
    (cy (-a) (-b)).continuousAt.eventually_lt continuousAt_const h.yLowerNeg,
    continuousAt_const.eventually_lt (cy (-a) b).continuousAt h.yUpperNeg]
    with p hl hh xl xu yl yu yl' yu'
  refine ⟨?_, ?_, xl, xu, yl, yu, yl', yu'⟩
  · intro t x y ht hx hy he
    exact hl (t,x,y) ⟨mem_box.mpr ⟨ht,hx,hy⟩,he⟩
  · intro t x y ht hx hy
    exact hh (t,x,y) ⟨mem_box.mpr ⟨ht.le,hx,hy⟩,ht⟩

/-- Every sufficiently close parameter has a simultaneous zero strictly
inside the prescribed box. No regular-value restriction on the parameters
or nondegeneracy condition on the central solution is required. -/
theorem eventually_exists_zero (ha : 0 < a) (hb : 0 < b)
    (hT : Continuous (fun z : P × ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hX : Continuous (fun z : P × ℝ × ℝ => X z.1 z.2.1 z.2.2))
    (hY : Continuous (fun z : P × ℝ × ℝ => Y z.1 z.2.1 z.2.2))
    (h : Signs a b (T p₀) (X p₀) (Y p₀)) :
    ∀ᶠ p in 𝓝 p₀, ∃ t x y, |t| < a ∧ |x| < b ∧ |y| < b ∧
      T p t x y = 0 ∧ X p t x = 0 ∧ Y p t y = 0 := by
  filter_upwards [eventually_signs hT hX hY h] with p hp
  exact exists_zero ha hb (hT.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hX.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hY.comp (continuous_const.prodMk continuous_id)).continuousOn hp

/-- For sufficiently small positive scales, the central residuals have
the same strict sign properties as the quadratic. This statement concerns
directions in the fixed box with half-widths 1, M, M. -/
theorem eventually_scaled_signs {k M : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {G H : ℝ → ℝ → ℝ}
    (hQ : Signs 1 M (quadT k) (quadX k) (quadX k))
    (hF : Continuous (fun z : ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2))
    (hG : Continuous (fun z : ℝ × ℝ => G z.1 z.2))
    (hH : Continuous (fun z : ℝ × ℝ => H z.1 z.2))
    (eF : (fun z : ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2 - quadT k z.1 z.2.1 z.2.2)
      =o[𝓝 0] (fun z => ‖z‖ ^ 2))
    (eG : (fun z : ℝ × ℝ => G z.1 z.2 - quadX k z.1 z.2) =o[𝓝 0] (fun z => ‖z‖ ^ 2))
    (eH : (fun z : ℝ × ℝ => H z.1 z.2 - quadX k z.1 z.2) =o[𝓝 0] (fun z => ‖z‖ ^ 2)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Signs 1 M
      (fun t x y => F (r*t) (r*x) (r*y) / r^2)
      (fun t x => G (r*t) (r*x) / r^2)
      (fun t y => H (r*t) (r*y) / r^2) := by
  have ct : Continuous (fun z : ℝ × ℝ × ℝ => quadT k z.1 z.2.1 z.2.2) :=
    (continuous_quadratic k).fst
  have cx : Continuous (fun z : ℝ × ℝ => quadX k z.1 z.2) := by unfold quadX; fun_prop
  obtain ⟨f,cf,f₀,fr⟩ := exists_continuous_dilation hF ct
    (fun r z => quadT_scale k r z.1 z.2.1 z.2.2) eF
  obtain ⟨g,cg,g₀,gr⟩ := exists_continuous_dilation hG cx
    (fun r z => quadX_scale k r z.1 z.2) eG
  obtain ⟨h,ch,h₀,hr⟩ := exists_continuous_dilation hH cx
    (fun r z => quadX_scale k r z.1 z.2) eH
  have hinit : Signs 1 M (fun t x y => f 0 (t,x,y)) (fun t x => g 0 (t,x))
      (fun t y => h 0 (t,y)) := by
    rw [f₀,g₀,h₀]
    exact hQ
  have hnear := eventually_signs (p₀ := 0)
    (T := fun r t x y => f r (t,x,y)) (X := fun r t x => g r (t,x))
    (Y := fun r t y => h r (t,y)) cf cg ch hinit
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hpos, hnear.filter_mono nhdsWithin_le_nhds] with r hp hs
  simpa only [fr r hp.ne', gr r hp.ne', hr r hp.ne', Prod.smul_mk, smul_eq_mul] using hs

/-- The higher-corank quadratic forces a nearby simultaneous zero under
every sufficiently small joint perturbation preserving the sparse dependencies.
The three expansions hold only at the central parameter. The neighborhood
of that parameter may depend on the neighborhood of the root. -/
theorem eventually_exists_zero_of_quadratic {k : ℝ} (hk : k < 0)
    (hT : Continuous (fun z : P × ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hX : Continuous (fun z : P × ℝ × ℝ => X z.1 z.2.1 z.2.2))
    (hY : Continuous (fun z : P × ℝ × ℝ => Y z.1 z.2.1 z.2.2))
    (eT : (fun z : ℝ × ℝ × ℝ => T p₀ z.1 z.2.1 z.2.2 - quadT k z.1 z.2.1 z.2.2)
      =o[𝓝 0] (fun z => ‖z‖ ^ 2))
    (eX : (fun z : ℝ × ℝ => X p₀ z.1 z.2 - quadX k z.1 z.2) =o[𝓝 0] (fun z => ‖z‖ ^ 2))
    (eY : (fun z : ℝ × ℝ => Y p₀ z.1 z.2 - quadX k z.1 z.2) =o[𝓝 0] (fun z => ‖z‖ ^ 2))
    (U : Set (ℝ × ℝ × ℝ)) (hU : U ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ t x y, (t,x,y) ∈ U ∧ T p t x y = 0 ∧ X p t x = 0 ∧ Y p t y = 0 := by
  obtain ⟨M,hM,hQ⟩ := quadratic_signs hk
  have hscale := eventually_scaled_signs (F := T p₀) (G := X p₀) (H := Y p₀) hQ
    (hT.comp (continuous_const.prodMk continuous_id))
    (hX.comp (continuous_const.prodMk continuous_id))
    (hY.comp (continuous_const.prodMk continuous_id)) eT eX eY
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ Icc ((-1 : ℝ),-M,-M) (1,M,M), r • z ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z _
    have c : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => q.1 • q.2) := by fun_prop
    exact (c.continuousAt (x := (0,z))).preimage_mem_nhds (by simpa using hU)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hp,hs,hu⟩ := (hpos.and (hscale.and (hsmall.filter_mono nhdsWithin_le_nhds))).exists
  let T' (p : P) (t x y : ℝ) := T p (r*t) (r*x) (r*y) / r^2
  let X' (p : P) (t x : ℝ) := X p (r*t) (r*x) / r^2
  let Y' (p : P) (t y : ℝ) := Y p (r*t) (r*y) / r^2
  have ct : Continuous (fun z : P × ℝ × ℝ × ℝ => T' z.1 z.2.1 z.2.2.1 z.2.2.2) :=
    (hT.comp (f := fun z : P × ℝ × ℝ × ℝ => (z.1,r*z.2.1,r*z.2.2.1,r*z.2.2.2))
      (by fun_prop)).div_const _
  have cx : Continuous (fun z : P × ℝ × ℝ => X' z.1 z.2.1 z.2.2) :=
    (hX.comp (f := fun z : P × ℝ × ℝ => (z.1,r*z.2.1,r*z.2.2)) (by fun_prop)).div_const _
  have cy : Continuous (fun z : P × ℝ × ℝ => Y' z.1 z.2.1 z.2.2) :=
    (hY.comp (f := fun z : P × ℝ × ℝ => (z.1,r*z.2.1,r*z.2.2)) (by fun_prop)).div_const _
  filter_upwards [eventually_exists_zero (p₀ := p₀) zero_lt_one hM ct cx cy hs] with p hz
  obtain ⟨t,x,y,ht,hx,hy,et,ex,ey⟩ := hz
  have hn : r^2 ≠ 0 := pow_ne_zero 2 hp.ne'
  exact ⟨r*t,r*x,r*y, hu (t,x,y) (mem_box.mpr ⟨ht.le,hx.le,hy.le⟩),
    (div_eq_zero_iff.mp et).resolve_right hn, (div_eq_zero_iff.mp ex).resolve_right hn,
    (div_eq_zero_iff.mp ey).resolve_right hn⟩

end CQL.SparseBox
