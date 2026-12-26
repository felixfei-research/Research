import NeutralFrohlichActualHilbertProbeMass

/-! Uniform first-order remainder for actual C¹ compact functions.
Compactness of the derivative gives uniform continuity, and the
geometric mean-value estimate provides the uniform difference
bound, not a supplied pointwise remainder. -/
noncomputable section
open Set Filter
namespace NeutralFrohlichGram
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_derivative_uniformContinuous (f : X→E)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    UniformContinuous (fderiv ℝ f) :=
  (hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv le_rfl)

theorem compact_uniform_first_order_remainder (f : X→E)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∀ ε>0, ∃ δ>0, ∀ x y : X, ‖y-x‖<δ →
      ‖f y-f x-fderiv ℝ f x (y-x)‖≤ε*‖y-x‖ := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (compact_derivative_uniformContinuous f hf hc) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x y hy
  let g : X→E := fun z => f z-fderiv ℝ f x z
  have hder (z : X) : HasFDerivAt g (fderiv ℝ f z-fderiv ℝ f x) z :=
    ((hf.differentiable le_rfl).differentiableAt.hasFDerivAt).sub (fderiv ℝ f x).hasFDerivAt
  have hB (z : X) (hz : z∈Metric.ball x δ) :
      ‖fderiv ℝ f z-fderiv ℝ f x‖≤ε := by
    have hh : dist (fderiv ℝ f z) (fderiv ℝ f x)<ε := h (Metric.mem_ball.mp hz)
    simpa only [dist_eq_norm] using hh.le
  have hR := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hder z).hasFDerivWithinAt) hB (Metric.mem_ball_self hδ)
    (by simpa only [Metric.mem_ball,dist_eq_norm] using hy)
  convert hR using 1
  congr 1
  dsimp [g]
  rw [map_sub]
  abel
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.compact_derivative_uniformContinuous
#print axioms NeutralFrohlichGram.compact_uniform_first_order_remainder
