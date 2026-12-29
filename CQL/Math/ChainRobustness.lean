module

public import CQL.Math.ChainLimits
public import CQL.Math.IsolationNeighborhood
public import CQL.Math.InvariantTangents
public import CQL.Math.FlowWindows

/-!
# Robustness of point limits

December C.3. If all benchmark compact internal chain sets inside a
fixed compact container are single hyperbolic zeros, nearby fields
have only singleton chain sets there. We do not assume that one can
track the same trajectory uniformly on unbounded time windows.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Filter Set Metric
open scoped Topology
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace P]

/-- Short interface for the actual four chain-set conditions on a fixed
container. It does not assert that the container itself is invariant. -/
structure Inside (D : Set E) (Φ : ℝ → E → E) (K : Set E) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  sub : K ⊆ D
  invariant : ∀ t ≥ 0, Φ t '' K = K
  chain : InternallyChainTransitive Φ K

theorem chain_robust {D U : Set E} {F : P → E → E} {Φ : P → ℝ → E → E} {a : P}
    (hD : IsCompact D) (hu : IsOpen U) (hd : D ⊆ U)
    (smooth : ∀ b, ∀ x ∈ U, ContDiffAt ℝ 1 (F b) x)
    (close : ∀ L ⊆ U, IsCompact L → ∀ ε > (0:ℝ), ∀ᶠ b in 𝓝 a, ∀ x ∈ L,
      ‖F b x - F a x‖ < ε ∧ ‖fderiv ℝ (F b) x - fderiv ℝ (F a) x‖ < ε)
    (hΦ : ContinuousOn (fun p : ℝ × E => Φ a p.1 p.2) (Ici 0 ×ˢ D))
    (h0 : ∀ b, ∀ x ∈ D, Φ b 0 x = x)
    (hadd : ∀ b, ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Φ b (t+s) x = Φ b t (Φ b s x))
    (hsol : ∀ b, ∀ x ∈ D, IsIntegralCurveOn (fun t => Φ b t x) (fun _ => F b) (Ici 0))
    (hpos : ∀ x ∈ D, ∀ t ≥ 0, Φ a t x ∈ U)
    (single : ∀ L, Inside D (Φ a) L → ∃ p, L = {p} ∧
      ∀ z ∈ (fderiv ℝ (F a) p).toLinearMap.charpoly.aroots ℂ, z.re ≠ 0) :
    ∀ᶠ b in 𝓝 a, ∀ K, Inside D (Φ b) K → K.Subsingleton := by
  by_contra hn
  obtain ⟨b,hb,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose K hh hne using hbad
  have within (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : MapsTo (Φ (b n) t) (K n) (K n) := by
    intro x hx
    rw [← (hh n).invariant t ht]
    exact mem_image_of_mem _ hx
  have hw := flow_windows (Φ := fun n => Φ (b n)) (G := fun n => F (b n))
    (K := K) (l := atTop) hD hd (smooth a) hΦ (h0 a) (hsol a) hpos
    (fun n => (hh n).sub)
    (fun n x hx => h0 _ x ((hh n).sub hx)) (fun n x hx => hsol _ x ((hh n).sub hx))
    within (fun ε he => (hb.eventually (close D hd hD ε he)).mono
      (fun _ h x hx => (h x hx).1))
  obtain ⟨j,L,hj,hln,hk,hs,hlim,hi,hc⟩ := exists_subseq_chain_limit
    (Φ := fun n => Φ (b n)) (K := K) hD (fun n => (hh n).nonempty)
    (fun n => (hh n).compact) (fun n => (hh n).sub) (fun n => (hh n).invariant)
    (fun n => (hh n).chain) (fun n x hx => hadd _ x ((hh n).sub hx)) hΦ hw
  obtain ⟨p,rfl,hp⟩ := single L ⟨hln,hk,hs,hi,hc⟩
  have hpu := hd (hs (mem_singleton p))
  obtain ⟨r,hr,hiso⟩ := neighborhood (G := F) (l := 𝓝 a) (hu.mem_nhds hpu)
    (smooth a p hpu) hp (fun i x hx => (smooth i x hx).differentiableAt one_ne_zero)
    (fun A hA ha ε he => (close A hA ha ε he).mono (fun _ h x hx => (h x hx).2))
  obtain ⟨n,hprox,huni⟩ := ((hlim r hr).and
    ((hb.comp hj.tendsto_atTop).eventually hiso)).exists
  apply (hne (j n)).not_subsingleton
  refine huni _ ?_ (hh (j n)).compact (tangent_of_invariant (hh (j n)).invariant
    (fun x hx => hsol _ x ((hh (j n)).sub hx)))
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hprox.1 x hx
  exact mem_ball.mpr (mem_singleton_iff.mp hy ▸ hxy)

end CQL.Isolation
