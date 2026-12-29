module

public import CQL.JointCycle.Persistent
public import CQL.Monodromy.Chart
public import CQL.StableGraph.Graph
import Mathlib.Tactic.FinCases

/-!
# Five independent coordinates for the robust table

The first pair encodes arbitrary strictly positive frequencies summing
to one, including frequencies whose projection lies outside the square.
The remaining three coordinates are the literal affine discrepancies.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust.Θ

open Set Filter AnalyticFlow StableGraph
open scoped Topology ContDiff

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
  {z : JointChart} {y : Joint} {p : ℝ × ℝ} {t : ℝ}

def chartOpen : Set JointChart := {z | ∀ i, 0 < θ.freq z.1 i}

def statisticAt (z : JointChart) : Joint := (θ.freq z.1, θ.weighted z.1 + z.2)

def physicalAt (z : JointChart) : Joint := sufficientToJoint (θ.statisticAt z)

def readJoint (y : Joint) : JointChart := (θ.project y, fun i => θ.discrepancy i y)

def readStatistic (y : Joint) : JointChart :=
  ((y.1 0 / θ.a, (y.1 2 - θ.c) / θ.b), θ.errors y)

theorem read_transform (y : Joint) :
    θ.readStatistic (jointToSufficient y) = θ.readJoint y := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact θ.errors_eq _ i

theorem read_statistic (z : JointChart) :
    θ.readStatistic (θ.statisticAt z) = z := by
  refine Prod.ext (θ.project_plane z.1) (funext fun i => ?_)
  change θ.errors (θ.statisticAt z) i = z.2 i
  rw [θ.errors_eq]
  change θ.weighted z.1 i + z.2 i -
    θ.weighted (θ.project (sufficientToJoint (θ.plane z.1))) i = _
  rw [θ.project_plane, add_sub_cancel_left]

theorem statistic_domain (z : JointChart) :
    θ.statisticAt z ∈ sufficientStateDomain Classes ↔ z ∈ θ.chartOpen :=
  ⟨fun h => h.1.1,fun h => ⟨((θ.plane_admissible z.1).mpr h).1,mem_univ _⟩⟩

theorem physical_domain (z : JointChart) :
    θ.physicalAt z ∈ jointStateDomain Classes ↔ z ∈ θ.chartOpen :=
  (sufficientToJoint_mem_iff _).trans (θ.statistic_domain _)

theorem statistic_read (hy : y ∈ sufficientStateDomain Classes) :
    θ.statisticAt (θ.readStatistic y) = y := by
  apply Prod.ext (θ.freq_project ((sufficientToJoint_mem_iff _).mpr hy))
  funext i
  change θ.weighted (θ.project (sufficientToJoint y)) i + θ.errors y i = y.2 i
  rw [θ.errors_eq, add_sub_cancel]

theorem read_domain (hy : y ∈ jointStateDomain Classes) : θ.readJoint y ∈ θ.chartOpen := by
  change ∀ i, 0 < θ.freq (θ.project y) i
  rw [θ.freq_project hy]
  exact hy.2.1

theorem physical_read (hy : y ∈ jointStateDomain Classes) :
    θ.physicalAt (θ.readJoint y) = y := by
  rw [physicalAt, ← θ.read_transform, θ.statistic_read ((jointToSufficient_mem_iff _).mpr hy)]
  exact sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hy.2.1)

theorem read_physical (hz : z ∈ θ.chartOpen) : θ.readJoint (θ.physicalAt z) = z := by
  rw [← θ.read_transform, physicalAt, jointToSufficient_sufficientToJoint (w := θ.statisticAt z)
    (mem_positiveFrequencyDomain.mpr hz), θ.read_statistic]

theorem analytic_statisticAt : ContDiff ℝ ω θ.statisticAt := by
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i <;>
    fin_cases i <;> dsimp [statisticAt,freq,weighted,X,Y] <;> fun_prop

theorem analytic_readStatistic : ContDiff ℝ ω θ.readStatistic := by
  refine ContDiff.prodMk ?_ (contDiff_pi.mpr fun i => ?_)
  · fun_prop
  · fin_cases i <;> dsimp [readStatistic,errors] <;> fun_prop

theorem analytic_readJoint : ContDiff ℝ ω θ.readJoint := by
  rw [show θ.readJoint = θ.readStatistic ∘ jointToSufficient from
    (funext θ.read_transform).symm]
  apply θ.analytic_readStatistic.comp
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i <;>
    fun_prop

theorem analytic_physicalAt : AnalyticOnNhd ℝ θ.physicalAt θ.chartOpen := by
  intro z hz
  have ha := θ.analytic_statisticAt
  have hc : ContDiffAt ℝ ω θ.physicalAt z := by
    refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) ha.fst.contDiffAt
    exact (contDiffAt_pi.mp ha.snd.contDiffAt i).div
      (contDiffAt_pi.mp ha.fst.contDiffAt i) (hz i).ne'
  exact hc.analyticAt

theorem chart_isOpen : IsOpen θ.chartOpen := by
  have he : θ.chartOpen = θ.statisticAt ⁻¹' (positiveFrequencyDomain Classes ×ˢ univ) := by
    ext z
    exact ⟨fun hz => ⟨mem_positiveFrequencyDomain.mpr hz,mem_univ _⟩,
      fun hz => mem_positiveFrequencyDomain.mp hz.1⟩
  rw [he]
  exact ((isOpen_positiveFrequencyDomain _).prod isOpen_univ).preimage
    θ.analytic_statisticAt.continuous

end CQL.Cycling.Robust.Θ
