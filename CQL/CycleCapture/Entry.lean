module

public import CQL.Hopf.Result
public import CQL.Welfare.RelabeledOrbits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Feasible profile at every phase of the specified orbit

The unit sensitivity here merely parametrizes a choice profile in the open
square. The actual learning process, including the entry word, runs at β.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric Cycling Cycling.Hopf
open scoped Topology
variable {β : Sensitivity} {q : ℝ → Pair} {τ : ℝ}

theorem attain_shares {p : Pair} (hp : p ∈ square) :
    ∃ w, shares 1 w = p := by
  obtain ⟨x,hx⟩ := (show p.1 ∈ range Real.sigmoid by rw [Real.range_sigmoid]; exact hp.1)
  obtain ⟨y,hy⟩ := (show p.2 ∈ range Real.sigmoid by rw [Real.range_sigmoid]; exact hp.2)
  exact ⟨![x,0,y],Prod.ext (by simpa [shares] using hx) (by simpa [shares] using hy)⟩

theorem plane_profile {p : Pair} (hp : p ∈ square) :
    ∃ w, (propensity baseTree 1 w,rewardMass baseTree 1 w) = planePoint p := by
  obtain ⟨w,hw⟩ := attain_shares hp
  refine ⟨w,?_⟩
  rw [baseTree,Cycling.propensity_eq,Cycling.rewardMass_eq,hw]
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [planePoint]; ring

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {e : S ≃ Classes}

theorem phase_profile (rel : TableRelabel T baseTree e) (h : AttractingCycle β q τ) (t : ℝ) :
    ∃ r : ChoiceProfile T.support,
      (selectionMass T r,profileRewardMass T r) = jointToSufficient
        (TableRelabel.state e.symm (sufficientToJoint (planePoint (q t)))) := by
  obtain ⟨w,hw⟩ := plane_profile (h.cycle.mem t)
  have he : (w ∘ e) ∘ e.symm = w := by ext; simp
  refine ⟨logitProfile T.support 1 (w ∘ e),?_⟩
  change (propensity T 1 (w ∘ e),rewardMass T 1 (w ∘ e)) =
    TableRelabel.state e.symm (jointToSufficient (sufficientToJoint (planePoint (q t))))
  rw [jointToSufficient_sufficientToJoint (w := planePoint (q t))
    (mem_positiveFrequencyDomain.mpr (h.statistic_curve.1 (mem_univ t)).1.1),← hw]
  apply Prod.ext
  · funext i
    exact (show propensity baseTree 1 w (e i) = propensity T 1 (w ∘ e) i by
      simpa only [he] using rel.propensity_eq 1 (w ∘ e) i).symm
  · funext i
    exact (show rewardMass baseTree 1 w (e i) = rewardMass T 1 (w ∘ e) i by
      simpa only [he] using rel.rewardMass_eq 1 (w ∘ e) i).symm

end CQL.Capture
