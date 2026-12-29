module

public import CQL.Dynamics.LocalAttraction
public import CQL.Dynamics.JointStoppedEuler
import Mathlib.Tactic.Linarith

/-!
# Deterministic capture after a late entry

December 24, Proposition A.10, physical pp. 57–58, lines 2474–2552.
The radius, tolerance and mesh threshold precede the choice of path.
A small cumulative-noise tail gives trapping. Its convergence then gives
joint convergence, by comparison at successively finer target accuracies.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace CQL.TimeMesh

variable {S : Type*} [Fintype S]
local notation "E" => Valuation S × Valuation S

/-- Continuity of the inverse chart is needed only at the target. In
particular, the terminal frequencies need no prior uniform lower bound. -/
private theorem joint_endpoint_near {p : E} (hp : p ∈ jointStateDomain S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∃ e > (0 : ℝ), ∀ q ∈ jointStateDomain S, ∀ y : E, dist y p < d →
      dist (jointToSufficient q) (jointToSufficient y) < e → dist q p < ε := by
  have hc : ContinuousAt sufficientToJoint (jointToSufficient p) :=
    (differentiableAt_sufficientToJoint (mem_positiveFrequencyDomain.mpr hp.2.1)).continuousAt
  obtain ⟨a,ha,hinv⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨d,hd,hpush⟩ := Metric.continuousAt_iff.mp
    (contDiff_jointToSufficient.continuous.continuousAt (x := p)) (a/2) (half_pos ha)
  refine ⟨d,hd,a/2,half_pos ha,?_⟩
  intro q hq y hy hclose
  have h := hinv ((dist_triangle (jointToSufficient q) (jointToSufficient y)
    (jointToSufficient p)).trans_lt (by linarith [hpush hy]))
  rwa [sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hq.2.1),
    sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hp.2.1)] at h

variable [DecidableEq S]

/-- For short windows, a close start suffices by stability. For long
windows, uniform attraction applies from a preceding date in K. Only
dates strictly preceding m are required to lie in K. -/
private theorem stopped_joint_endpoint (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    {p : E} (hp : p ∈ jointStateDomain S)
    (hs : LyapunovStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    {K : Set E} (hK : IsCompact K) (hD : K ⊆ jointStateDomain S)
    (hatt : ∀ ε > (0 : ℝ), ∃ b > (0 : ℝ), ∀ q ∈ K, ∀ t ≥ b, dist (jointFlow T β t q) p < ε)
    (hM : Tendsto M.step atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ b > (0 : ℝ), ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z noise : ℕ → E,
      (∀ j, z j ∈ jointStateDomain S) →
      (∀ j, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
        M.step j • sufficientDrift T β (jointToSufficient (z j)) + (noise (j+1) - noise j)) →
      (∀ l ≥ n, ‖noise l - noise n‖ ≤ η) →
      ∀ m ≥ n, (∀ j ∈ Finset.Ico n m, z j ∈ K) →
      (dist (z n) p < r ∨ b ≤ M.time m - M.time n) → dist (z m) p < ε := by
  obtain ⟨d,hd,e,he,hclose⟩ := joint_endpoint_near hp hε
  obtain ⟨r,hr,hstable⟩ := hs d hd
  obtain ⟨b,hb,hbK⟩ := hatt d hd
  obtain ⟨η,hη,N,hN⟩ := M.jointStoppedEulerTracking T β hK hD (show 0 ≤ b+1 by linarith) hM he
  refine ⟨min ε r,lt_min hε hr,b,hb,η,hη,N,?_⟩
  intro n hn z noise hz hrec hnoise m hm hloc hcase
  obtain ⟨hstep,htrack⟩ := hN n hn
  have estimate (k : ℕ) (hk : n ≤ k) (hkm : k < m) (ht : M.time m - M.time k ≤ b+1)
      (hy : dist (jointFlow T β (M.time m - M.time k) (z k)) p < d) :
      dist (z m) p < ε := by
    refine hclose _ (hz m) _ hy (htrack z noise hrec hnoise k hk m hkm.le ht
      (hloc k (Finset.mem_Ico.mpr ⟨hk,hkm⟩)) ?_)
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    exact hloc j (Finset.mem_Ico.mpr ⟨hk.trans hl,hu⟩)
  rcases lt_or_ge (M.time m - M.time n) b with hshort | hlong
  · have hstart := lt_min_iff.mp (hcase.resolve_right (not_le.mpr hshort))
    rcases hm.eq_or_lt with rfl | hnm
    · exact hstart.1
    · exact estimate n le_rfl hnm (by linarith)
        ((hstable _ (hz n) hstart.2).2 _ (jointFlow_zero T β (hz n))
          (jointFlow_trajectory T β (hz n)) _ (sub_nonneg.mpr (M.strict.monotone hnm.le)))
  · obtain ⟨k,hk,hkm,ht⟩ := M.exists_preceding_window hb hstep hlong
    exact estimate k hk hkm ht.2 (hbK _ (hloc k (Finset.mem_Ico.mpr ⟨hk,hkm⟩)) _ ht.1)

/-- The compact set and all thresholds are deterministic. The tail bound
alone traps the path in that compact set. Convergence of the cumulative
perturbation forces convergence to the locally attracting joint point. -/
theorem jointStableTrapping (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    {p : E} (hp : p ∈ jointStateDomain S)
    (hs : LocallyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    (hM : Tendsto M.step atTop (𝓝 0)) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ jointStateDomain S ∧
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z noise : ℕ → E,
      (∀ k, z k ∈ jointStateDomain S) →
      (∀ k, jointToSufficient (z (k+1)) - jointToSufficient (z k) =
        M.step k • sufficientDrift T β (jointToSufficient (z k)) + (noise (k+1) - noise k)) →
      dist (z n) p < r → (∀ l ≥ n, ‖noise l - noise n‖ ≤ η) →
      (∀ l ≥ n, z l ∈ K) ∧ ((∃ limit, Tendsto noise atTop (𝓝 limit)) → Tendsto z atTop (𝓝 p)) := by
  obtain ⟨R,hR,K,hK,hD,hinside,hatt⟩ := hs.jointFlow_compact_basin hp
  obtain ⟨r,hr,_,_,η,hη,N,hN⟩ := M.stopped_joint_endpoint T β hp hs.1 hK hD hatt hM hR
  refine ⟨K,hK,hD,r,hr,η,hη,N,?_⟩
  intro n hn z noise hz hrec hstart hnoise
  have trap (m : ℕ) : n ≤ m → z m ∈ K := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      apply hinside _ (hz m)
      refine hN n hn z noise hz hrec hnoise m hm ?_ (Or.inl hstart)
      intro j hj
      exact ih j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
  refine ⟨trap,?_⟩
  rintro ⟨limit,hlim⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,_,b,_,η',hη',N',hN'⟩ := M.stopped_joint_endpoint T β hp hs.1 hK hD hatt hM hε
  obtain ⟨i,hi⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq η' hη'
  let k := max (max n N') i
  have hkn : n ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hkN : N' ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hki : i ≤ k := le_max_right _ _
  have small (l : ℕ) (hl : k ≤ l) : ‖noise l - noise k‖ ≤ η' := by
    rw [← dist_eq_norm]
    exact (hi l (hki.trans hl) k hki).le
  filter_upwards [eventually_ge_atTop k,M.unbounded.eventually_ge_atTop (M.time k+b)] with m hm ht
  exact hN' k hkN z noise hz hrec small m hm
    (fun j hj => trap j (hkn.trans (Finset.mem_Ico.mp hj).1)) (Or.inr (by linarith))

/-- Deterministic implication for the physical recursion in (A.10)–(A.11).
The entry radius, noise tolerance and date threshold are uniform over
paths. Only the noise limit is allowed to be path-dependent. -/
theorem jointStableCapture (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    {p : E} (hp : p ∈ jointStateDomain S)
    (hs : LocallyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) p)
    (hM : Tendsto M.step atTop (𝓝 0)) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z noise : ℕ → E,
      (∀ k, z k ∈ jointStateDomain S) →
      (∀ k, jointToSufficient (z (k+1)) - jointToSufficient (z k) =
        M.step k • sufficientDrift T β (jointToSufficient (z k)) + (noise (k+1) - noise k)) →
      dist (z n) p < r → (∀ l ≥ n, ‖noise l - noise n‖ ≤ η) →
      (∃ limit, Tendsto noise atTop (𝓝 limit)) → Tendsto z atTop (𝓝 p) := by
  obtain ⟨_,_,_,r,hr,η,hη,N,hN⟩ := M.jointStableTrapping T β hp hs hM
  exact ⟨r,hr,η,hη,N,fun n hn z noise hz he hi ht => (hN n hn z noise hz he hi ht).2⟩

end CQL.TimeMesh
