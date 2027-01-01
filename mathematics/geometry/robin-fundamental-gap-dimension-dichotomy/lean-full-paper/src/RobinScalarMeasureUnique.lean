import RobinIntrinsicSurfaceUnique
import SteklovAffineGradient
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 850000
theorem planar_finite_measure_unique (μ ν : Measure (Point 2)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀ φ : Point 2→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→(∫ x,φ x ∂μ)=∫ x,φ x ∂ν) :
    μ=ν := by
  let N : Point 2→L[ℝ]ℝ:=EuclideanSpace.proj 0
  have hN : ‖N‖=1 := by
    have H := SharpSteklov.steklov_linear_gradient_norm N
    change (N (EuclideanSpace.single (0:Fin 2) 1))^2+(N (EuclideanSpace.single (1:Fin 2) 1))^2=‖N‖^2 at H
    have h0 : N (EuclideanSpace.single (0:Fin 2) 1)=1 := by simp [N,EuclideanSpace.single_apply]
    have h1 : N (EuclideanSpace.single (1:Fin 2) 1)=0 := by simp [N,EuclideanSpace.single_apply,show (1:Fin 2)≠0 by decide]
    rw [h0,h1,one_pow,zero_pow (by decide : (2:ℕ)≠0),add_zero] at H
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [←H]; norm_num)
  apply finite_unit_normal_measure_unique μ ν (fun _=>N) (fun _=>N) measurable_const measurable_const
    (ae_of_all _ fun _=>hN) (ae_of_all _ fun _=>hN)
  intro φ hφ hC v
  simp only [integral_mul_const]
  rw [H φ hφ hC]
#print axioms planar_finite_measure_unique
end RobinFull
