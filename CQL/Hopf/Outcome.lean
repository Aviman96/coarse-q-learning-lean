module

public import CQL.Hopf.Full
public import CQL.Hopf.Parameter

/-!
# E.1(iv). Supercritical emergence and attraction of the same periodic orbit

No Hopf theorem or Floquet stability criterion is assumed. The first
return is in physical coordinates. Uniform attraction follows by comparing
to the periodic branch at the integrated angle along each perturbed orbit.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

/-- The polar equation is exact on the scaled annulus, has a C¹ extension
after factoring out s², and has negative cubic coefficient in the limit.
The angular clock has unit speed in the limit. -/
structure RadialForm : Prop where
  parameter : ∀ s, (beta s : ℝ) = 8 + 8*(97/27)*s^2
  exact_field : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n ∈ unit, ∀ r ∈ band,
    point s n r ∈ square ∧ 0 < speed s n r ∧ 0 < dr s n r ∧
    planarDrift (beta s) (point s n r) =
      motion s n r (speed s n r) (speed s n r * (s^2*rate s n r))
  regular : ∀ x ∈ annulus, ContDiffAt ℝ 1 S (x,0) ∧ ContDiffAt ℝ 1 L (x,0)
  speed_limit : ∀ n r, speed 0 n r = 1
  radial_limit : ∀ n ∈ unit, ∀ r, rate 0 n r = 97/27*r*(1-r^2)

theorem radial_form : RadialForm := by
  refine ⟨fun _ => rfl,?_,zero_smooth,speed_zero,fun _ hn => rate_zero hn⟩
  filter_upwards [eventually_small] with s h n hn r hr
  exact ⟨(h.frame hn hr).interior,h.speed_pos hn hr,(h.frame hn hr).monotone,
    (h.motion_planar hn hr).symm⟩

/-- One physical cycle, with both coordinate representations of its
five-dimensional lift. Attraction uses the full relative state spaces. -/
structure AttractingCycle (β : Sensitivity) (q : ℝ → Pair) (P : ℝ) : Prop where
  cycle : Cycle β q P
  planar : Attracts square (range q) (Planar β)
  statistic_curve : IsSufficientTrajectoryOn baseTree β (planePoint ∘ q) univ
  statistic_period : Function.Periodic (planePoint ∘ q) P
  statistic_nonconstant : ∃ t, planePoint (q t) ≠ planePoint (q 0)
  statistic : Attracts (sufficientStateDomain Classes) (range (planePoint ∘ q)) (Sufficient β)
  joint_curve : IsJointTrajectoryOn baseTree β (sufficientToJoint ∘ planePoint ∘ q) univ
  joint_period : Function.Periodic (sufficientToJoint ∘ planePoint ∘ q) P
  joint_nonconstant : ∃ t, sufficientToJoint (planePoint (q t)) ≠ sufficientToJoint (planePoint (q 0))
  joint : Attracts (jointStateDomain Classes) (range (sufficientToJoint ∘ planePoint ∘ q)) (Joint β)

theorem Small.attracting {s : ℝ} (h : Small s) :
    ∃ (Y : ℝ → ℝ) (T : ℝ ≃o ℝ), Branch s Y ∧ Clock (tempo s Y) T ∧
      AttractingCycle (beta s) (path s Y T) (T turn) := by
  obtain ⟨Y,T,hy,ht,hp⟩ := h.cycle_exists
  obtain ⟨δ,hδ⟩ := h.trapping
  obtain ⟨t,hne⟩ := hp.nonconstant
  have hn : planePoint (path s Y T t) ≠ planePoint (path s Y T 0) := by
    intro he
    exact hne (by simpa using congrArg project he)
  refine ⟨Y,T,hy,ht,hp,h.attracts_planar hδ hy T,hp.sufficient,hp.periodic.comp planePoint,
    ⟨t,hn⟩,h.attracts_sufficient hδ hy T,hp.sufficient.toJoint,
    (hp.periodic.comp planePoint).comp sufficientToJoint,⟨t,?_⟩,h.attracts_joint hδ hy T hp⟩
  intro he
  have eq := congrArg jointToSufficient he
  exact hn ((joint_inverse (hp.sufficient.1 (mem_univ t))).symm.trans
    (eq.trans (joint_inverse (hp.sufficient.1 (mem_univ 0)))))

theorem produced_cycles : AboveEight (fun β => ∃ q P, Produced β q P ∧ AttractingCycle β q P) := by
  obtain ⟨δ,hδ,hs⟩ := scale_above eventually_small
  refine ⟨δ,hδ,fun β hβ => ?_⟩
  obtain ⟨Y,T,hy,ht,hp⟩ := (hs β hβ).attracting
  rw [beta_scale hβ.1.le] at hp
  exact ⟨_,_,⟨Y,T,hy,ht,rfl,rfl⟩,hp⟩

/-- December E.1(iv), the hyperbolic attracting cycle clause. -/
theorem hopf_attraction : ∃ δ > (0:ℝ), ∀ β : Sensitivity, (β:ℝ) ∈ Ioo 8 (8+δ) →
    ∃ q P, AttractingCycle β q P := by
  obtain ⟨δ,hδ,h⟩ := produced_cycles
  refine ⟨δ,hδ,fun β hβ => ?_⟩
  obtain ⟨q,P,_,hp⟩ := h β hβ
  exact ⟨q,P,hp⟩

/-- One family works for all accuracies. It is defined on a full interval
above eight and approaches the equilibrium uniformly in phase. -/
def Emerging (A : Sensitivity → (ℝ → Pair) → ℝ → Prop) : Prop :=
  ∃ (q : Sensitivity → ℝ → Pair) (P : Sensitivity → ℝ),
    AboveEight (fun β => A β (q β) (P β)) ∧
    ∀ ε > (0:ℝ), AboveEight (fun β => |P β - 2*π/√3| < ε ∧
      ∀ t, dist (q β t) center < ε ∧ |radiusSq (q β t)/((β:ℝ)-8) - 27/776| < ε)

theorem emerging_cycles : Emerging AttractingCycle := by
  obtain ⟨δ,hδ,h⟩ := produced_cycles
  choose! q P hq hp using h
  refine ⟨q,P,⟨δ,hδ,hp⟩,fun ε he => ?_⟩
  obtain ⟨d,hd,H⟩ := produced_asymptotics he
  refine ⟨min δ d,lt_min hδ hd,fun β hβ =>
    H β ⟨hβ.1,hβ.2.trans_le (add_le_add_right (min_le_right _ _) _)⟩ _ _
      (hq β ⟨hβ.1,hβ.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩)⟩

/-- Planar supercritical Hopf bifurcation at β = 8. -/
theorem planar_hopf : Crossing ∧ RadialForm ∧
    Emerging (fun β q P => Cycle β q P ∧ Attracts square (range q) (Planar β)) := by
  obtain ⟨q,P,⟨δ,hδ,h⟩,hs⟩ := emerging_cycles
  exact ⟨crossing,radial_form,q,P,⟨δ,hδ,fun β hβ =>
    ⟨(h β hβ).cycle,(h β hβ).planar⟩⟩,hs⟩

/-- Printed item (iv), with uniform attraction in both joint charts. -/
theorem printed_hopf : Crossing ∧ RadialForm ∧ Emerging AttractingCycle :=
  ⟨crossing,radial_form,emerging_cycles⟩

end CQL.Cycling.Hopf
