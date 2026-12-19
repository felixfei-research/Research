import MakPWITLaw

open MeasureTheory Finset
open scoped ENNReal
namespace MakWindow
variable {V Ω : Type*} [Fintype V] [Nonempty V] [MeasurableSpace Ω]

/-- The exact normalized uniform root average, allowing infinite total mass
locally before the nonnegative transport bound is applied. -/
noncomputable def uniformRootAverage (f : V→ℝ≥0∞) : ℝ≥0∞ :=
  (∑ v : V, f v)/(Fintype.card V : ℝ≥0∞)

theorem uniform_root_transport (μ : Measure Ω) (a : Ω→V→V→ℝ≥0∞) :
    (∫⁻ ω, uniformRootAverage (fun i => ∑ j : V, a ω i j) ∂μ) =
      ∫⁻ ω, uniformRootAverage (fun j => ∑ i : V, a ω i j) ∂μ := by
  apply lintegral_congr
  intro ω
  simp only [uniformRootAverage]
  rw [sum_comm]

/-- Averaging a real rooted observable over a uniformly chosen vertex gives
the ordinary normalized trace when its input is the diagonal. -/
theorem root_trace_average (A : Matrix V V ℝ) :
    (∑ i : V, A i i)/(Fintype.card V : ℝ) =
      Matrix.trace A/(Fintype.card V : ℝ) := rfl
end MakWindow
