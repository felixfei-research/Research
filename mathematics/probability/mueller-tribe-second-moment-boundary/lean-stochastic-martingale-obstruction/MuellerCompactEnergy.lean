import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

/-- A common nonnegative cutoff controls the singular source on any measurable
compact test support, even when the potential is infinite on the collision set. -/
theorem sourceMass_le_cutoffEnergy (ν : Measure X) (V : X → ℝ≥0∞)
    (K : Set X) (hK : MeasurableSet K) (hV : Measurable V)
    (q : X → ℝ≥0∞) (hq : ∀ x ∈ K, 1 ≤ q x) :
    (ν.withDensity V) K ≤ ∫⁻ x, V x * q x ∂ν := by
  rw [withDensity_apply _ hK, ← lintegral_indicator hK]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    calc V x = V x * 1 := (mul_one _).symm
         _ ≤ V x * q x := mul_le_mul_left' (hq x hx) _
  · simp [Set.indicator_of_notMem hx]

theorem cutoffEnergy_controls_source_ae (m : Measure S) (ν : S → Measure X)
    (V q : X → ℝ≥0∞) (K : Set X) (hK : MeasurableSet K)
    (hV : Measurable V) (hq : ∀ x ∈ K, 1 ≤ q x)
    (hMeas : AEMeasurable (fun s => ∫⁻ x, V x * q x ∂ν s) m)
    (hEnergy : (∫⁻ s, ∫⁻ x, V x * q x ∂ν s ∂m) ≠ ⊤) :
    ∀ᵐ s ∂m, ((ν s).withDensity V) K < ⊤ := by
  filter_upwards [ae_lt_top' hMeas hEnergy] with s hs
  exact (sourceMass_le_cutoffEnergy (ν s) V K hK hV q hq).trans_lt hs

#print axioms cutoffEnergy_controls_source_ae
end
end MuellerMartingale
