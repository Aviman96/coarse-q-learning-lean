module

public import CQL.Examples.Cycling
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sufficient-statistic affine plane

Appendix E, lines 2819–2852, equations (E.3)–(E.7), physical PDF pp. 82–83.
The coordinates of a state are the historical frequencies and reward statistics `(x,y)`.
The open square is contained in the full admissible chart.
-/

@[expose] public section

noncomputable section

namespace CQL.Cycling

abbrev State := Valuation Classes × Valuation Classes

/-- Coordinates of the historical frequencies. -/
def project (z : State) : ℝ × ℝ := (3 * z.1 0, 3 * z.1 2 - 1)

def projectLinear (dz : State) : ℝ × ℝ := (3 * dz.1 0, 3 * dz.1 2)

/-- The three affine discrepancies in (E.4). -/
def errors (z : State) : Valuation Classes :=
  ![z.2 0, z.2 1 - z.1 2 + z.1 0 + 1/3, z.2 2 - 3/2 * z.1 2 + 3/4]

def errorsLinear (dz : State) : Valuation Classes :=
  ![dz.2 0, dz.2 1 - dz.1 2 + dz.1 0, dz.2 2 - 3/2 * dz.1 2]

/-- The affine plane in the hyperplane of total frequency one. -/
def plane : Set State := {z | (∑ i, z.1 i) = 1 ∧ errors z = 0}

/-- Affine parametrization (E.5). -/
def planePoint (p : ℝ × ℝ) : State :=
  (![p.1 / 3, (2 - p.1 - p.2) / 3, (1 + p.2) / 3],
   ![0, (p.2 - p.1) / 3, (p.2 - 1/2) / 2])

def planeVelocity (u : ℝ × ℝ) : State :=
  (![u.1 / 3, (-u.1 - u.2) / 3, u.2 / 3],
   ![0, (u.2 - u.1) / 3, u.2 / 2])

/-- Exactly the coordinates for which all three historical frequencies are positive. -/
def chartDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ -1 < p.2 ∧ p.1 + p.2 < 2}

theorem square_subset_chartDomain : Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ⊆ chartDomain := by
  rintro p ⟨hq, hr⟩
  exact ⟨hq.1, by linarith [hr.1], by linarith [hq.2, hr.2]⟩

theorem planePoint_mem_plane (p : ℝ × ℝ) : planePoint p ∈ plane := by
  constructor
  · rw [Fin.sum_univ_three]
    dsimp [planePoint]
    ring
  · funext i
    fin_cases i <;> dsimp [errors, planePoint] <;> ring

@[simp] theorem project_planePoint (p : ℝ × ℝ) : project (planePoint p) = p := by
  apply Prod.ext <;> dsimp [project, planePoint] <;> ring

theorem planePoint_admissible_iff (p : ℝ × ℝ) :
    planePoint p ∈ sufficientStateDomain Classes ↔ p ∈ chartDomain := by
  constructor
  · intro hp
    have h₀ : 0 < p.1 / 3 := hp.1.1 0
    have h₁ : 0 < (2 - p.1 - p.2) / 3 := hp.1.1 1
    have h₂ : 0 < (1 + p.2) / 3 := hp.1.1 2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hq, hr, hsum⟩
    refine ⟨⟨?_, (planePoint_mem_plane p).1⟩, Set.mem_univ _⟩
    intro i
    fin_cases i <;> dsimp [planePoint] <;> linarith

theorem project_mem_chartDomain {z : State} (hz : z ∈ sufficientStateDomain Classes) :
    project z ∈ chartDomain := by
  have hs := hz.1.2
  rw [Fin.sum_univ_three] at hs
  change 0 < 3 * z.1 0 ∧ -1 < 3 * z.1 2 - 1 ∧ 3 * z.1 0 + (3 * z.1 2 - 1) < 2
  exact ⟨by linarith [hz.1.1 0], by linarith [hz.1.1 2], by linarith [hz.1.1 1]⟩

/-- Keeping the same normalized frequencies and subtracting the discrepancies from
the reward statistics produces the comparison point on the plane. -/
theorem sub_planePoint_project {z : State} (hs : ∑ i, z.1 i = 1) :
    z - planePoint (project z) = (0, errors z) := by
  rw [Fin.sum_univ_three] at hs
  apply Prod.ext <;> funext i <;> fin_cases i <;> dsimp [project, planePoint, errors] <;> linarith

theorem planePoint_project {z : State} (hz : z ∈ plane) : planePoint (project z) = z := by
  have h := sub_planePoint_project hz.1
  rw [hz.2] at h
  exact (sub_eq_zero.mp h).symm

/-- Valuations (E.6) on the full admissible chart, including coordinates outside the square. -/
theorem planePoint_valuation {p : ℝ × ℝ} (hp : p ∈ chartDomain) :
    (planePoint p).2 / (planePoint p).1 = recovered (3/2) p.1 p.2 := by
  have hb : 0 < 2 - p.1 - p.2 := by linarith [hp.2.2]
  have hc : 0 < 1 + p.2 := by linarith [hp.2.1]
  funext i
  fin_cases i
  · exact zero_div _
  · change ((p.2 - p.1) / 3) / ((2 - p.1 - p.2) / 3) = (p.2 - p.1) / (2 - p.1 - p.2)
    field_simp [hb.ne']
  · change ((p.2 - 1/2) / 2) / ((1 + p.2) / 3) = 3/2 * (p.2 - 1/2) / (1 + p.2)
    field_simp [hc.ne']

/-- The coordinate form of the plane field. -/
def planarDrift (β : Sensitivity) (p : ℝ × ℝ) : ℝ × ℝ :=
  shares β (recovered (3/2) p.1 p.2) - p

theorem planarDrift_eq (β : Sensitivity) (p : ℝ × ℝ) :
    planarDrift β p =
      (Real.sigmoid ((β : ℝ) * -bValue p.1 p.2) - p.1,
       Real.sigmoid ((β : ℝ) * (cValue (3/2) p.2 - bValue p.1 p.2)) - p.2) := by
  simp [planarDrift, shares, recovered, Prod.sub_def]

/-- The affine discrepancies satisfy the linear equation at every admissible state. -/
theorem errorsLinear_sufficientDrift (β : Sensitivity) {z : State}
    (_hz : z ∈ sufficientStateDomain Classes) :
    errorsLinear (sufficientDrift baseTree β z) = -errors z := by
  simp only [sufficientDrift, baseTree, propensity_eq, rewardMass_eq]
  funext i
  fin_cases i <;> dsimp [errorsLinear, errors] <;> ring

/-- Away from the plane, the targets must use the current full valuation. -/
theorem projectLinear_sufficientDrift (β : Sensitivity) {z : State}
    (_hz : z ∈ sufficientStateDomain Classes) :
    projectLinear (sufficientDrift baseTree β z) = shares β (z.2 / z.1) - project z := by
  simp only [sufficientDrift, baseTree, propensity_eq]
  apply Prod.ext <;> dsimp [projectLinear, project] <;> ring

theorem sufficientDrift_planePoint (β : Sensitivity) {p : ℝ × ℝ} (hp : p ∈ chartDomain) :
    sufficientDrift baseTree β (planePoint p) = planeVelocity (planarDrift β p) := by
  simp only [sufficientDrift, baseTree, planePoint_valuation hp, propensity_eq, rewardMass_eq]
  apply Prod.ext <;> funext i <;> fin_cases i <;> dsimp [planeVelocity, planePoint, planarDrift] <;> ring

/-- The equation for the discrepancies holds along a solution throughout its time set. -/
theorem hasDerivWithinAt_errors {β : Sensitivity} {z : ℝ → State} {I : Set ℝ}
    (hz : IsSufficientTrajectoryOn baseTree β z I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u => errors (z u)) (-errors (z t)) I t := by
  have h := hz.2 t ht
  have hdx : HasDerivWithinAt (fun u => (z u).1) (sufficientDrift baseTree β (z t)).1 I t := by
    simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t h
  have hdy : HasDerivWithinAt (fun u => (z u).2) (sufficientDrift baseTree β (z t)).2 I t := by
    simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t h
  have dx := hasDerivWithinAt_pi.1 hdx
  have dy := hasDerivWithinAt_pi.1 hdy
  rw [← errorsLinear_sufficientDrift β (hz.1 ht)]
  apply hasDerivWithinAt_pi.2
  intro i
  fin_cases i
  · exact dy 0
  · exact (((dy 1).sub (dx 2)).add (dx 0)).add_const (1/3)
  · exact ((dy 2).sub ((dx 2).const_mul (3/2))).add_const (3/4)

/-- Exact exponential decay of the three discrepancies from every forward solution's
own initial data, on or off the plane. -/
theorem errors_decay {β : Sensitivity} {z : ℝ → State}
    (hz : IsSufficientTrajectoryOn baseTree β z (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    errors (z t) = Real.exp (-t) • errors (z 0) := by
  funext i
  have hf (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => Real.exp v * errors (z v) i) 0 (Set.Ici 0) u := by
    have he := hasDerivWithinAt_pi.1 (hasDerivWithinAt_errors hz hu) i
    apply ((Real.hasDerivAt_exp u).hasDerivWithinAt.mul he).congr_deriv
    change Real.exp u * errors (z u) i + Real.exp u * -errors (z u) i = 0
    ring
  have hnorm := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hf (C := 0) (by simp) (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) ht
  have hc : Real.exp t * errors (z t) i = errors (z 0) i := by
    simpa [Real.norm_eq_abs, sub_eq_zero] using hnorm
  change errors (z t) i = Real.exp (-t) * errors (z 0) i
  rw [Real.exp_neg, ← hc, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- A solution starting on the affine plane remains there. -/
theorem plane_invariant {β : Sensitivity} {z : ℝ → State}
    (hz : IsSufficientTrajectoryOn baseTree β z (Set.Ici 0)) (h₀ : z 0 ∈ plane) :
    Set.MapsTo z (Set.Ici 0) plane := by
  intro t ht
  exact ⟨(hz.1 ht).1.2, by rw [errors_decay hz ht, h₀.2, smul_zero]⟩

/-- Distance to the on-plane comparison point with the same frequencies. The product
and function-space norms are the finite supremum norms used by the shared core. -/
theorem norm_sub_planePoint_decay {β : Sensitivity} {z : ℝ → State}
    (hz : IsSufficientTrajectoryOn baseTree β z (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖z t - planePoint (project (z t))‖ = Real.exp (-t) * ‖errors (z 0)‖ := by
  rw [sub_planePoint_project (hz.1 ht).1.2, errors_decay hz ht, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- In particular, distance to the portion of the plane in the model's phase space
is at most the explicit exponential comparison bound. -/
theorem infDist_plane_le {β : Sensitivity} {z : ℝ → State}
    (hz : IsSufficientTrajectoryOn baseTree β z (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (z t) (plane ∩ sufficientStateDomain Classes) ≤
      Real.exp (-t) * ‖errors (z 0)‖ := by
  have hm : planePoint (project (z t)) ∈ plane ∩ sufficientStateDomain Classes :=
    ⟨planePoint_mem_plane _, (planePoint_admissible_iff _).2 (project_mem_chartDomain (hz.1 ht))⟩
  calc
    _ ≤ dist (z t) (planePoint (project (z t))) := Metric.infDist_le_dist_of_mem hm
    _ = _ := (dist_eq_norm _ _).trans (norm_sub_planePoint_decay hz ht)

end CQL.Cycling
