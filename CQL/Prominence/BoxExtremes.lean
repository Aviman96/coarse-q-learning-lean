module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Appendix G.12, lines 5855–5862, PDF p. 123. A box slice permits at most
rank-many fractional coordinates at an extreme point. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Prominence

variable {n r : ℕ}

def boxFiber (A : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (b : Fin r → ℝ) : Set (Fin n → ℝ) :=
  Icc 0 1 ∩ A ⁻¹' {b}

def fractionalCoordinates (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < 1

private def coordinateInclusion (s : Finset (Fin n)) : (s → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := if h : i ∈ s then v ⟨i,h⟩ else 0
  map_add' v w := by funext i; by_cases hi : i ∈ s <;> simp [hi]
  map_smul' t v := by funext i; by_cases hi : i ∈ s <;> simp [hi]

private theorem kernel_direction_zero {A : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)} {b : Fin r → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ (boxFiber A b).extremePoints ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, i ∉ fractionalCoordinates x → d i = 0) (hA : A d = 0) : d = 0 := by
  have hb : A x = b := hx.1.2
  have near (i : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, x i + t * d i ∈ Icc (0 : ℝ) 1 := by
    by_cases hi : i ∈ fractionalCoordinates x
    · obtain ⟨lo,up⟩ := (Finset.mem_filter.mp hi).2
      have hc : Tendsto (fun t : ℝ => x i + t * d i) (𝓝 0) (𝓝 (x i)) := by
        have hcont : Continuous (fun t : ℝ => x i + t * d i) := by fun_prop
        simpa using hcont.tendsto (0 : ℝ)
      have he : ∀ᶠ t : ℝ in 𝓝 0, x i + t * d i ∈ Ioo (0 : ℝ) 1 := hc (Ioo_mem_nhds lo up)
      exact he.mono fun _ h => ⟨h.1.le,h.2.le⟩
    · exact .of_forall fun t => by simpa [hd i hi] using ⟨hx.1.1.1 i, hx.1.1.2 i⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr near)
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have htδ : t < δ := half_lt_self hδ
  have pos := h (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
  have neg := h (y := -t) (by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
  have hplus : x + t • d ∈ boxFiber A b :=
    ⟨⟨fun i => (pos i).1, fun i => (pos i).2⟩, by simp [hb,hA]⟩
  have hminus : x - t • d ∈ boxFiber A b := by
    refine ⟨⟨fun i => ?_,fun i => ?_⟩, by simp [hb,hA]⟩
    · simpa [sub_eq_add_neg] using (neg i).1
    · simpa [sub_eq_add_neg] using (neg i).2
  have eqn := hx.2 hplus hminus (mem_openSegment_add_sub x (t • d))
  have hz : t • d = 0 := by simpa using eqn
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

/-- Every extreme point of the box cut by affine equalities, with the rank of the
actual linear map. This includes dependent rows and zero-dimensional boxes. -/
theorem fractionalCoordinates_card_le_rank {A : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)} {b : Fin r → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ (boxFiber A b).extremePoints ℝ) :
    (fractionalCoordinates x).card ≤ Module.finrank ℝ (LinearMap.range A) := by
  let s := fractionalCoordinates x
  let e := coordinateInclusion s
  have inj : Function.Injective (A.rangeRestrict.comp e) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have he := kernel_direction_zero hx (e v) (fun i hi => by simp [e,coordinateInclusion,s,hi])
      (congrArg Subtype.val (show (A.rangeRestrict.comp e) v = 0 from hv))
    funext i
    simpa [e,coordinateInclusion,i.property] using congrFun he i.val
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective inj

private theorem boxFiber_isCompact (A : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (b : Fin r → ℝ) :
    IsCompact (boxFiber A b) :=
  isCompact_Icc.inter_right (isClosed_singleton.preimage A.continuous_of_finiteDimensional)

/-- A maximizer of the primary linear objective with a secondary linear objective
maximized among all ties, at an extreme point of the original compact feasible set. -/
theorem exists_lexicographic_extreme {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hn : K.Nonempty)
    (c t : (Fin n → ℝ) →ₗ[ℝ] ℝ) : ∃ x ∈ K.extremePoints ℝ,
    (∀ y ∈ K, c y ≤ c x) ∧ ∀ z ∈ K, c z = c x → t z ≤ t x := by
  let F := {x ∈ K | ∀ y ∈ K, c y ≤ c x}
  have expF : IsExposed ℝ K F := fun _ => ⟨c.toContinuousLinearMap,rfl⟩
  obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hn c.continuous_of_finiteDimensional.continuousOn
  have compF := expF.isCompact hK
  let G := {x ∈ F | ∀ y ∈ F, t y ≤ t x}
  have expG : IsExposed ℝ F G := fun _ => ⟨t.toContinuousLinearMap,rfl⟩
  obtain ⟨q,hq,ht⟩ := compF.exists_isMaxOn ⟨p,hp,hm⟩ t.continuous_of_finiteDimensional.continuousOn
  obtain ⟨x,hx⟩ := (expG.isCompact compF).extremePoints_nonempty ⟨q,hq,ht⟩
  refine ⟨x,(expF.isExtreme.trans expG.isExtreme).extremePoints_subset_extremePoints hx, hx.1.1.2, ?_⟩
  intro z hz he
  exact hx.1.2 z ⟨hz, fun y hy => (hx.1.1.2 y hy).trans_eq he.symm⟩

/-- Exact affine-fiber rank bound for a linear optimum with a linear tie-break. -/
theorem exists_sparse_box_max (A : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (c t : (Fin n → ℝ) →ₗ[ℝ] ℝ) {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) :
    ∃ z ∈ boxFiber A (A x), (fractionalCoordinates z).card ≤ Module.finrank ℝ (LinearMap.range A) ∧
      (∀ y ∈ boxFiber A (A x), c y ≤ c z) ∧ ∀ y ∈ boxFiber A (A x), c y = c z → t y ≤ t z := by
  obtain ⟨z,hz,hm,ht⟩ := exists_lexicographic_extreme (boxFiber_isCompact A (A x)) ⟨x,hx,rfl⟩ c t
  exact ⟨z,hz.1,fractionalCoordinates_card_le_rank hz,hm,ht⟩

end CQL.Prominence
