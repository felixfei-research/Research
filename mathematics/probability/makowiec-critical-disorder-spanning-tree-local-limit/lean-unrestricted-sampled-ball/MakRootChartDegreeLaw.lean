import MakSampledTestExtraction
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

theorem finite_true_marked_incidence_bound (T : Ω→SimpleGraph V) (ω : Ω)
    (x : Sym2 V→ℝ) (b S : ℝ) (o : V) :
    let N := completeConductanceNetwork x b
    (∑' f, if (completeLow x S f ∧ (N.head f=o ∨ N.tail f=o)) ∧ treeMark T ω f=true
      then (1:ℝ≥0∞) else 0)≤(treeDegree T ω o:ℝ≥0∞) := by
  classical
  dsimp only
  let N := completeConductanceNetwork x b
  let D := (T ω).incidenceFinset o
  have hh (f : Sym2 V) :
      (completeLow x S f ∧ (N.head f=o ∨ N.tail f=o)) ∧ treeMark T ω f=true → f∈D := by
    rintro ⟨⟨_,h⟩,ht⟩
    have hE : f∈(T ω).edgeSet := by simpa [treeMark] using ht
    have hO : o∈f := h.elim (fun h => h ▸ f.out_fst_mem) (fun h => h ▸ f.out_snd_mem)
    exact (SimpleGraph.mem_incidenceFinset _ _ f).mpr ⟨hE,hO⟩
  calc
    _ ≤ ∑' f : Sym2 V, if f∈D then (1:ℝ≥0∞) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro f
      by_cases h : (completeLow x S f ∧ (N.head f=o ∨ N.tail f=o)) ∧ treeMark T ω f=true
      · rw [if_pos h,if_pos (hh f h)]
      · rw [if_neg h]; exact zero_le _
    _ = (D.card:ℝ≥0∞) := by
      rw [tsum_eq_sum (s:=D) (fun f hf => if_neg hf)]
      simp
    _ = _ := by simp [D,treeDegree]

namespace RootWindow
variable {Ω : Type*} [MeasurableSpace Ω]
local instance : MeasurableSpace BondShape := ⊤

theorem root_count_test_from_joint
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : ℕ→Ω→BondShape) (Q₀ : Ω→BondShape)
    (m : ∀ n ω,FiberIndex (Q n ω)→Bool) (m₀ : ∀ ω,FiberIndex (Q₀ ω)→Bool)
    (x : ∀ n ω,FiberIndex (Q n ω)→ℝ) (x₀ : ∀ ω,FiberIndex (Q₀ ω)→ℝ)
    (hjoint : ∀ (Φ : (Q : BondShape)→(FiberIndex Q→ℝ)→(FiberIndex Q→Bool)→ℝ) C,
      0≤C → (∀ q σ,Continuous (fun y => Φ q y σ))→(∀ q y σ,|Φ q y σ|≤C) →
      Tendsto (fun n => ∫ ω,Φ (Q n ω) (x n ω) (m n ω) ∂μ) atTop
        (𝓝 (∫ ω,Φ (Q₀ ω) (x₀ ω) (m₀ ω) ∂μ)))
    (hD : ∀ n,Measurable (fun ω => chartMarkedRootTest (Q n ω) (m n ω) []))
    (hd : Measurable (fun ω => chartMarkedRootTest (Q₀ ω) (m₀ ω) []))
    (hBd : ∀ n,(∫⁻ ω,(chartMarkedRootTest (Q n ω) (m n ω) []:ℝ≥0∞) ∂μ)≤2)
    (M : ℕ) :
    (∫⁻ ω,min (M:ℝ≥0∞) (chartMarkedRootTest (Q₀ ω) (m₀ ω) []:ℝ≥0∞) ∂μ)≤2 := by
  apply transfer_clipped_root_degree μ _ _ M hD hd hBd
  let Φ (q : BondShape) (_ : FiberIndex q→ℝ) (σ : FiberIndex q→Bool) :=
    (min M (chartMarkedRootTest q σ []):ℝ)
  exact hjoint Φ M (by positivity) (fun q σ => continuous_const)
    (fun q y σ => by dsimp [Φ]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast min_le_left M _)
end RootWindow
end MakWindow
