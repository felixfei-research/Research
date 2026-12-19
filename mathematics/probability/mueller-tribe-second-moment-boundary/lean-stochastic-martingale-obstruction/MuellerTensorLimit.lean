import MuellerBracketEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section

variable {Y : Type*} [MeasurableSpace Y]

/-- Close the test equation under bounded pointwise convergence of both the tests
and their kinetic readouts, using the finite restrictions to a common support.
The time-integrated kinetic and singular measures are separate. -/
theorem tensor_sequence_passes_to_C2_test
    (ρ₀ ρt ρkin ρpot : Measure Y)
    [IsFiniteMeasure ρ₀] [IsFiniteMeasure ρt] [IsFiniteMeasure ρkin] [IsFiniteMeasure ρpot]
    (a b : ℕ → Y → ℝ) (A B : Y → ℝ)
    (hMa : ∀ n, Measurable (a n)) (hMb : ∀ n, Measurable (b n))
    (ca cb : ℝ)
    (hBa : ∀ n y, ‖a n y‖ ≤ ca) (hBb : ∀ n y, ‖b n y‖ ≤ cb)
    (hLa : ∀ y, Tendsto (fun n => a n y) atTop (𝓝 (A y)))
    (hLb : ∀ y, Tendsto (fun n => b n y) atTop (𝓝 (B y)))
    (hEq : ∀ n,(∫ y,a n y ∂ρt) = (∫ y,a n y ∂ρ₀) +
       (1/2)*(∫ y,b n y ∂ρkin) + (∫ y,a n y ∂ρpot)) :
    (∫ y,A y ∂ρt) = (∫ y,A y ∂ρ₀) +
       (1/2)*(∫ y,B y ∂ρkin) + (∫ y,A y ∂ρpot) := by
  have dcta (m : Measure Y) [IsFiniteMeasure m] :
      Tendsto (fun n => ∫ y,a n y ∂m) atTop (𝓝 (∫ y,A y ∂m)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ca)
      (fun n => (hMa n).aestronglyMeasurable) (integrable_const ca)
      (fun n => Eventually.of_forall (hBa n)) (Eventually.of_forall hLa)
  have dctb : Tendsto (fun n => ∫ y,b n y ∂ρkin) atTop (𝓝 (∫ y,B y ∂ρkin)) :=
    tendsto_integral_of_dominated_convergence (fun _ => cb)
      (fun n => (hMb n).aestronglyMeasurable) (integrable_const cb)
      (fun n => Eventually.of_forall (hBb n)) (Eventually.of_forall hLb)
  have hr := ((dcta ρ₀).add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2))).mul dctb)).add (dcta ρpot)
  exact tendsto_nhds_unique (dcta ρt) (hr.congr' (Eventually.of_forall fun n => (hEq n).symm))

#print axioms tensor_sequence_passes_to_C2_test
end
end MuellerMartingale
