import AABPoissonClockOrder
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open OnlineTreeControl Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem genuineCheapPoisson_actual_path_square {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) (k : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (b : (Fin k → PoissonMarkedOffer n) → ℝ → ℝ)
    (X : (Fin k → PoissonMarkedOffer n) → Fin k → ℝ)
    (hb : ∀ᵐ u ∂Measure.pi (fun _ : Fin k => cheapPoissonPointLaw n h M), Integrable (b u) μ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin k => cheapPoissonPointLaw n h M),
      let T := fun i => (u i).2.1
      ((∑ e,X u e) - (∫ a,b u a ∂μ))^2 =
        (∑ e,(X u e)^2) +
          2 * (∑ e,(beforeJumpSum T (X u) (T e) - strictPrimitive μ (b u) (T e)) * X u e) -
          2 * ∫ a,(beforeJumpSum T (X u) a - strictPrimitive μ (b u) a) * b u a ∂μ := by
  filter_upwards [hb, genuineCheapPoisson_clock_strict_order hn hh hM k] with u hbu hTu
  exact actual_path_compensated_square μ (b u) hbu _ (X u) hTu

#print axioms genuineCheapPoisson_actual_path_square
end AABFluid
