module

public import CQL.Math.WindowTracking
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Subdivision of finite internal chains

December 24, Lemma C.2, lines 3658–3662, p. 72. All chains have at least
one step, including a return to the initial point. Split each long segment
at successive times T. The inserted jumps have zero length and the final
piece retains the original jump.
-/

@[expose] public section
open Set
namespace CQL

variable {E : Type*} [MetricSpace E]

/-- A nonempty internal chain with a specified jump tolerance and allowed durations.
For durations in `Ici T` this is the finite witness in `InternallyChainTransitive`. -/
def InternalChain (Φ : ℝ → E → E) (K : Set E) (ε : ℝ) (I : Set ℝ) (p q : E) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ nodes : ℕ → E, ∃ duration : ℕ → ℝ,
    nodes 0 = p ∧ nodes n = q ∧ (∀ i ≤ n, nodes i ∈ K) ∧ ∀ i < n, duration i ∈ I ∧
      (∀ h ∈ Icc (0:ℝ) (duration i), Φ h (nodes i) ∈ K) ∧
      dist (Φ (duration i) (nodes i)) (nodes (i+1)) < ε

/-- Chain recurrence relative to a region. The whole orbit segments lie in the region. -/
def ChainRecurrentIn (Φ : ℝ → E → E) (K : Set E) (z : E) : Prop :=
  z ∈ K ∧ ∀ ε > (0:ℝ), ∀ T > (0:ℝ), InternalChain Φ K ε (Ici T) z z

variable {Φ : ℝ → E → E} {K : Set E} {ε T : ℝ} {I : Set ℝ} {p q : E}

theorem InternallyChainTransitive.chainRecurrentIn
    (hc : InternallyChainTransitive Φ K) (hp : p ∈ K) : ChainRecurrentIn Φ K p :=
  ⟨hp, hc p hp p hp⟩

namespace InternalChain

/-- One complete internal orbit segment, with its terminal jump. -/
def Step (Φ : ℝ → E → E) (K : Set E) (ε : ℝ) (I : Set ℝ) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ t ∈ I, (∀ h ∈ Icc (0:ℝ) t, Φ h x ∈ K) ∧ dist (Φ t x) y < ε

/-- Transitive closure allows one to replace each step by several steps. -/
theorem iff_transGen :
    InternalChain Φ K ε I p q ↔ Relation.TransGen (Step Φ K ε I) p q := by
  constructor
  · rintro ⟨n, hn, w, d, rfl, rfl, hw, hd⟩
    have step (i : ℕ) (hi : i < n) : Step Φ K ε I (w i) (w (i+1)) :=
      ⟨hw _ hi.le, hw _ hi, d i, hd i hi⟩
    suffices ∀ m, 0 < m → m ≤ n → Relation.TransGen (Step Φ K ε I) (w 0) (w m) from
      this n hn le_rfl
    intro m
    induction m with
    | zero => exact fun hm => (Nat.lt_irrefl _ hm).elim
    | succ m ih =>
      intro _ hm
      by_cases h : m = 0
      · subst m
        exact .single (step 0 hm)
      · exact (ih (Nat.pos_of_ne_zero h) (Nat.le_of_succ_le hm)).tail (step m hm)
  · intro hc
    induction hc using Relation.TransGen.head_induction_on with
    | @single a ha =>
      obtain ⟨ha, hq, t, ht, hstay, hjump⟩ := ha
      refine ⟨1, Nat.zero_lt_one, (fun i => Nat.casesOn i a (fun _ => q)),
        (fun _ => t), rfl, rfl, ?_, ?_⟩
      · rintro (_|i) _
        · exact ha
        · exact hq
      · intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hi)
        exact ⟨ht, hstay, hjump⟩
    | @head a b hab _ ih =>
      obtain ⟨ha, _, t, ht, hstay, hjump⟩ := hab
      obtain ⟨n, _, w, d, hw0, hwn, hw, hd⟩ := ih
      refine ⟨n+1, Nat.succ_pos _, (fun i => Nat.casesOn i a w),
        (fun i => Nat.casesOn i t d), rfl, hwn, ?_, ?_⟩
      · rintro (_|i) hi
        · exact ha
        · exact hw _ (Nat.le_of_succ_le_succ hi)
      · rintro (_|i) hi
        · refine ⟨ht, hstay, ?_⟩
          change dist (Φ t a) (w 0) < ε
          rwa [hw0]
        · exact hd _ (Nat.lt_of_succ_lt_succ hi)

/-- Increase the jump tolerance or enlarge the set of permitted durations. -/
theorem Step.mono {δ : ℝ} {J : Set ℝ} (hε : ε ≤ δ) (hI : I ⊆ J) :
    Step Φ K ε I ≤ Step Φ K δ J := by
  rintro x y ⟨hx, hy, t, ht, hstay, hjump⟩
  exact ⟨hx, hy, t, hI ht, hstay, hjump.trans_le hε⟩

theorem mono {δ : ℝ} {J : Set ℝ} (hc : InternalChain Φ K ε I p q)
    (hε : ε ≤ δ) (hI : I ⊆ J) : InternalChain Φ K δ J p q :=
  iff_transGen.mpr (Relation.TransGen.mono (Step.mono hε hI) p q (iff_transGen.mp hc))

/-- Concatenate two nonempty internal chains. -/
theorem trans {r : E} (hpq : InternalChain Φ K ε I p q) (hqr : InternalChain Φ K ε I q r) :
    InternalChain Φ K ε I p r :=
  iff_transGen.mpr ((iff_transGen.mp hpq).trans (iff_transGen.mp hqr))

private theorem split_step
    (hadd : ∀ x ∈ K, ∀ t ≥ 0, ∀ s ≥ 0, Φ (t+s) x = Φ t (Φ s x))
    (hε : 0 < ε) (hT : 0 < T) :
    Step Φ K ε (Ici T) ≤ Relation.TransGen (Step Φ K ε (Icc T (2*T))) := by
  rintro x y ⟨hx, hy, t, (ht : T ≤ t), hstay, hjump⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (t / T)
  replace hm := (div_le_iff₀ hT).mp hm
  induction m generalizing t x with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hm
    exact (hT.not_ge (ht.trans hm)).elim
  | succ m ih =>
    by_cases hshort : t ≤ 2*T
    · exact .single ⟨hx, hy, t, ⟨ht, hshort⟩, hstay, hjump⟩
    have hrem : T ≤ t - T := by linarith
    have hnew := hstay T ⟨hT.le, ht⟩
    refine Relation.TransGen.head (b := Φ T x)
      ⟨hx, hnew, T, ⟨le_rfl, by linarith⟩, ?_, by rwa [dist_self]⟩ ?_
    · exact fun h hh => hstay h ⟨hh.1, hh.2.trans ht⟩
    · apply ih (x := Φ T x) (t := t - T) hnew hrem
      · intro h hh
        rw [← hadd x hx h hh.1 T hT.le]
        exact hstay _ ⟨add_nonneg hh.1 hT.le, (le_sub_iff_add_le.mp hh.2)⟩
      · rwa [← hadd x hx _ (hT.le.trans hrem) T hT.le, sub_add_cancel]
      · rw [Nat.cast_succ, add_mul, one_mul] at hm
        exact sub_le_iff_le_add.mpr hm

/-- Each duration at least T may be replaced by durations in [T, 2T].
The flow law is needed only at points of the set. -/
theorem subdivide (hc : InternalChain Φ K ε (Ici T) p q)
    (hadd : ∀ x ∈ K, ∀ t ≥ 0, ∀ s ≥ 0, Φ (t+s) x = Φ t (Φ s x))
    (hε : 0 < ε) (hT : 0 < T) :
    InternalChain Φ K ε (Icc T (2*T)) p q :=
  iff_transGen.mpr (Relation.TransGen.closed (split_step hadd hε hT) p q (iff_transGen.mp hc))

/-- A jump, endpoint changes and a flow approximation consume the tolerance
of a single step in the target set. -/
theorem Step.transfer {Ψ : ℝ → E → E} {L : Set E} {r : ℝ} {x y u v : E}
    (hs : Step Φ K r (Icc T (2*T)) x y)
    (hr : r ≤ ε/4)
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) L L)
    (hflow : ∀ t ∈ Icc T (2*T), ∀ x ∈ K, ∀ y ∈ L,
      dist x y < r → dist (Φ t x) (Ψ t y) < ε/2)
    (hu : u ∈ L) (hv : v ∈ L) (hxu : dist x u < r) (hyv : dist y v < r) :
    Step Ψ L ε (Ici T) u v := by
  obtain ⟨hx, _, t, ht, _, hjump⟩ := hs
  refine ⟨hu, hv, t, ht.1, fun h hh => hmap h hh.1 hu, ?_⟩
  have h := hflow t ht x hx u hu hxu
  rw [dist_comm] at h
  linarith only [h, hr, hjump, hyv, dist_triangle4 (Ψ t u) (Φ t x) y v]

/-- Transfer a chain of bounded durations to a nearby positively invariant set.
The endpoints may be prescribed independently. A uniform estimate for one step
suffices, regardless of the total number of steps. -/
theorem transfer {Ψ : ℝ → E → E} {L : Set E} {r : ℝ} {a b : E}
    (hc : InternalChain Φ K r (Icc T (2*T)) p q)
    (hr : r ≤ ε/4)
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) L L)
    (hproj : ∀ x ∈ K, ∃ y ∈ L, dist x y < r)
    (hflow : ∀ t ∈ Icc T (2*T), ∀ x ∈ K, ∀ y ∈ L,
      dist x y < r → dist (Φ t x) (Ψ t y) < ε/2)
    (ha : a ∈ L) (hb : b ∈ L) (hpa : dist p a < r) (hqb : dist q b < r) :
    InternalChain Ψ L ε (Ici T) a b := by
  rw [iff_transGen] at hc ⊢
  induction hc generalizing b with
  | single h => exact .single (h.transfer hr hmap hflow ha hb hpa hqb)
  | @tail x y _ hs ih =>
    obtain ⟨u, hu, hxu⟩ := hproj x hs.1
    exact (ih hu hxu).tail (hs.transfer hr hmap hflow hu hb hxu hqb)

end InternalChain
end CQL
