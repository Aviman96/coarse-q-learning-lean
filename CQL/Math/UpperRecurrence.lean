module

public import CQL.Math.CompactConvergence

/-!
# Upper semicontinuity under eventual positive invariance

December C.2. Closeness of vector fields on the compact set suffices
for this step. Perturbed forward solutions are only required for the
parameters sufficiently close to the benchmark.
-/

@[expose] public section
noncomputable section
namespace CQL.Persistence
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι}
variable {D : Set E} {F : E → E} {Φ : ℝ → E → E} {G : ι → E → E} {Ψ : ι → ℝ → E → E}

theorem upper_recurrence (hD : IsCompact D) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
    (h : Forward D F Φ)
    (hg : ∀ᶠ i in l, Forward D (G i) (Ψ i) ∧ ∀ x ∈ D, ContDiffAt ℝ 1 (G i) x)
    (hc : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ D, ‖G i x - F x‖ < ε)
    {V : Set E} (ho : IsOpen V) (hs : recurrent D Φ ⊆ V) :
    ∀ᶠ i in l, recurrent D (Ψ i) ⊆ V := by
  classical
  let good (i : ι) := Forward D (G i) (Ψ i) ∧ ∀ x ∈ D, ContDiffAt ℝ 1 (G i) x
  let A (i : ι) := if good i then G i else F
  let B (i : ι) := if good i then Ψ i else Φ
  have ha (i : ι) : Forward D (A i) (B i) ∧ ∀ x ∈ D, ContDiffAt ℝ 1 (A i) x := by
    by_cases hi : good i
    · simp only [A,B,ite_eq_left hi]
      exact hi
    · simpa only [A,B,ite_eq_right hi] using And.intro h hf
  have hca (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ D, ‖A i x - F x‖ < ε := by
    filter_upwards [hg,hc ε he] with i hi hi'
    simpa only [A,ite_eq_left (show good i from hi)] using hi'
  have hcont := h.continuous hD hf
  have hw := Isolation.flow_windows (G := A) (Φ := B) (K := fun _ => D)
    hD (Subset.refl _) hf hcont h.zero (fun x hx => (h.sol x hx).curve)
    (fun x hx t ht => h.maps t ht hx) (fun _ => Subset.refl _)
    (fun i => (ha i).1.zero) (fun i x hx => ((ha i).1.sol x hx).curve)
    (fun i => (ha i).1.maps) hca
  have he := eventually_chainRecurrentIn_subset (Φ := B) hD
    (fun i => (ha i).1.add hD (ha i).2) hcont h.maps hw ho hs
  filter_upwards [hg,he] with i hi hsub
  change recurrent D (B i) ⊆ V at hsub
  simpa only [B,ite_eq_left (show good i from hi)] using hsub

end CQL.Persistence
