module

public import CQL.Avoidance.HistorySeparation
public import CQL.Avoidance.ResidenceLoss

/-!
# Avoidance of an expanding point

No regularity of the complementary spectrum is required. The expansion
test is a single complex left observation of the full derivative. The
stochastic assumptions are stated on the original filtration, before
any conditioning or choice of a date.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Metric
open scoped Topology

variable {Ω I E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} [Fintype I] [Nonempty I]
    {κ : Prior I} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {W : ℕ → Ω → E} {u : Ω → ℕ → E} {p : E} {f : E → E} {A : E →L[ℝ] E}
    {X Y : ℕ → Ω → ℂ} {r₀ C B b D : ℝ} {z : ℂ} {L : Obs E}

theorem avoid_expanding (hf : HasStrictFDerivAt f A p)
    (hz : 0 < z.re) (hL : ∀ w, L (A w) = z * L w)
    (hw : ∀ k, Measurable[F k] (W k)) (hu : ∀ k, Measurable (fun ω => u ω k))
    (he : ∀ ω j, W (j+1) ω - W j ω =
      commonGain κ j • f (W j ω) + (u ω (j+1) - u ω j))
    (hi : ∀ ω k, L (u ω (k+1) - u ω k) = (commonGain κ k : ℂ) * X k ω)
    (hd : Maximal P F κ u D) (hD : 0 < D)
    (h : Test P F X Y (active W p r₀) C B b)
    (h₀ : 0 < r₀) (hC : 0 < C) (hB : 0 < B) (hb : 0 < b) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun k => W k ω) atTop (𝓝 p) := by
  obtain ⟨ε,hε,η,hη,hη',hs⟩ := h.calendar hC hB hb hz κ hi
  obtain ⟨M,hM,ht⟩ := hd.choose hD (half_pos hη)
  obtain ⟨r,hr,δ,hδ,θ,hθ,hc⟩ := path_diameter hf hz hL hM hε
  let R := min r r₀
  have hR : 0 < R := lt_min hr h₀
  have hn : ∀ m, P (resident W p R m) = 0 := by
    intro m
    by_contra hp
    have hg : 0 < P.real (resident W p R m) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun hh => hp
        ((measureReal_eq_zero_iff (measure_ne_top P _)).mp hh)))
    have hh := retain_history hw hu hg (min_le_right r r₀) hη hη' ht
    have ha : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop 1
    obtain ⟨n,hg',hn,hκ,hδ'⟩ := (hh.and ((eventually_gt_atTop 0).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (priorMass κ))).and
        (ha.eventually (gt_mem_nhds hδ))))).exists
    have hn' := scale_pos hn
    obtain ⟨U,G,hU,hp',h₁,h₂,hG,h₃,h₄⟩ := hg' _ (mul_pos hθ hn')
    have hd' := hc hn' (mesh_pos κ n) (fun k => (mesh_upper κ hn k).trans_lt hδ')
      (mesh_atTop κ n)
    obtain ⟨T,hT,hT'⟩ := (hd'.and (eventually_ge_atTop n)).exists
    obtain ⟨i,hi',j,hj',hij⟩ := hs hn hκ hT' hU hp' h₂ hG h₃
    have hpath (ω : Ω) (hω : ω ∈ G) :
        Path f p r (mesh κ n) T (M*scale n) (fun k => W (n+k) ω)
          (shiftedNoise u n ω) :=
      restart he (fun k hk => ((h₄ ω hω).1 k hk).trans_le (min_le_left r r₀))
        (h₄ ω hω).2 T
    exact hij.not_ge (hT (hpath i hi'.2) (hpath j hj'.2) (h₁ i hi'.1 j hj'.1))
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hn)
  intro ω hω
  have hω' : Tendsto (fun k => W k ω) atTop (𝓝 p) := not_not.mp hω
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hω'.eventually (ball_mem_nhds p hR))
  exact mem_iUnion.mpr ⟨m,resident_iff.mpr hm⟩

end CQL.Avoidance
