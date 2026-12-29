module

public import CQL.PlaneCycle.Transport
public import CQL.Dynamics.SufficientCoordinates

/-!
# Feasible initial data and nonstationarity on the invariant plane

The reduced equation has a unique forward trajectory through every
feasible point. The conclusion for nonconstant trajectories therefore
requires no separate existence or irreversibility assumption.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ} {w γ : ℝ → Joint}

theorem Θ.reduced_forward (θ : Θ) (β : Sensitivity) (q : ℝ × ℝ)
    (hq : ∀ s, 0 < θ.freq q s) :
    ∃ p : ℝ → ℝ × ℝ, p 0 = q ∧ IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0) ∧
      ∀ p' : ℝ → ℝ × ℝ, p' 0 = q → IsIntegralCurveOn p' (fun _ => θ.field β) (Ici 0) →
        EqOn p' p (Ici 0) := by
  obtain ⟨w,hw₀,hw,hu⟩ := exists_unique_sufficient_forward θ.tree β (θ.plane q)
    ((θ.plane_admissible q).mpr hq)
  refine ⟨θ.readPlane ∘ w,by rw [Function.comp_apply,hw₀,θ.read_plane],
    Θ.read_solution hw ⟨q,hw₀.symm⟩,?_⟩
  intro p' hp' hp t ht
  have hd : ∀ s, 0 < θ.freq (p' 0) s := hp'.symm ▸ hq
  have he := hu _ (congrArg θ.plane hp') (θ.lift_plane (θ.stays_feasible hp hd) hp) ht
  exact (θ.read_plane _).symm.trans (congrArg θ.readPlane he)

theorem SourceData.stationary (h : SourceData θ β V)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (h₀ : ∀ s, 0 < θ.freq (p 0) s) (he : p 0 = shares β V) :
    ∀ t ≥ 0, p t = p 0 := by
  obtain ⟨q,_,_,hu⟩ := θ.reduced_forward β (p 0) h₀
  have hc : IsIntegralCurveOn (fun _ => p 0) (fun _ => θ.field β) (Ici 0) := by
    intro t _
    change HasDerivWithinAt (fun _ => p 0) (θ.field β (p 0)) (Ici 0) t
    rw [show θ.field β (p 0) = 0 by rw [he,θ.zero_of_sve h.equilibrium]]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  intro t ht
  exact (hu p rfl hp (mem_Ici.mpr ht)).trans
    (hu (fun _ => p 0) rfl hc (mem_Ici.mpr ht)).symm

theorem PlanarCycle.nonstationary (h : PlanarCycle θ β V)
    (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (h₀ : ∀ s, 0 < θ.freq (p 0) s) (hne : ∃ t ≥ 0, p t ≠ p 0) :
    PlanarOrbit θ β p := by
  obtain ⟨t,ht,hn⟩ := hne
  exact h.planar p hp h₀ fun he => hn (h.toSourceData.stationary hp h₀ he t ht)

theorem PlanarCycle.sufficient_nonstationary (h : PlanarCycle θ β V)
    (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : w 0 ∈ range θ.plane) (hne : ∃ t ≥ 0, w t ≠ w 0) :
    SufficientOrbit θ β w := by
  apply h.sufficient w hw h₀
  intro he
  obtain ⟨t,ht,hn⟩ := hne
  have hd : ∀ s, 0 < θ.freq (θ.readPlane (w 0)) s := by
    apply (θ.plane_admissible _).mp
    rw [Θ.plane_exact hw h₀ le_rfl]
    exact hw.1 (mem_Ici.mpr le_rfl)
  have he' : θ.readPlane (w 0) = shares β V := by rw [he,θ.read_plane]
  have hc := h.toSourceData.stationary (Θ.read_solution hw h₀) hd he' t ht
  exact hn ((Θ.plane_exact hw h₀ ht).symm.trans
    ((congrArg θ.plane hc).trans (Θ.plane_exact hw h₀ le_rfl)))

end CQL.Cycling.Robust
