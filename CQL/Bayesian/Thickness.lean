module

public import CQL.Bayesian.InducedPrior
public import CQL.Bayesian.UniformTransfer
public import CQL.Bayesian.LawStream

/-!
# Quantitative prior hypotheses for both experiments

The pushforward along the model map is supported on exactly the
specified compact family. Arbitrary weak neighborhoods of the target
point mass contain all pushforwards meeting a sufficiently small
concentration tolerance. Identification holds even at the boundary.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set Metric Filter
open scoped Topology
variable {S Y B : Type*} [Fintype S] [Fintype Y]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : (S → Y → ℝ) → B} {q : S → Law Y}

theorem neighborhood (hf : LipschitzWith 1 f)
    {U : Set (ProbabilityMeasure B)} (hu : U ∈ 𝓝 (diracProba (f (weights q)))) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∀ P : ProbabilityMeasure (S → Y → ℝ), concentrated (P : Measure (S → Y → ℝ)) q δ →
        P.map f ∈ U := by
  by_contra! hn
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose δ hd he P hp hu' using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have hc : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun n => (hd n).le) he ht
  have hm := weak_limit hf (P := P) hc (Eventually.of_forall fun n => ⟨hd n,hp n⟩)
  obtain ⟨n,h⟩ := (hm.eventually hu).exists
  exact hu' n h

variable [DecidableEq S] {T : ReducedTree S} (D : Model T Y)

theorem identified_laws {p q : S → Law Y}
    (h : lawMap D (weights p) = lawMap D (weights q)) : p = q := by
  let φ : Selector T.support := fun ω => ⟨_,(T.support.menu_ne ω.val ω.property).choose_spec⟩
  apply D.identified φ
  exact Law.ext fun j => congrFun (congrFun h φ) j

theorem identified_signals (α : Law (Selector T.support)) {p q : S → Law Y}
    (h : signalMap D α (weights p) = signalMap D α (weights q)) : p = q := by
  obtain ⟨z⟩ := (inferInstance : Nonempty α.Live)
  apply identified_laws D
  funext φ j
  exact mul_left_cancel₀ z.property.ne' (congrFun (congrFun h (fun _ => φ)) (z,j))

def transfers (f : (S → Y → ℝ) → B) (q : S → Law Y) : Prop :=
  ∀ U ∈ 𝓝 (diracProba (f (weights q))),
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∀ P : ProbabilityMeasure (S → Y → ℝ), concentrated (P : Measure (S → Y → ℝ)) q δ →
        P.map f ∈ U

theorem law_neighborhood (q : S → Law Y) : transfers (lawMap D) q :=
  fun _ hu => neighborhood (lawMap_lipschitz D) hu

theorem signal_neighborhood (α : Law (Selector T.support)) (q : S → Law Y) :
    transfers (signalMap D α) q :=
  fun _ hu => neighborhood (signalMap_lipschitz D α) hu

end CQL.Bayesian.Thickness
