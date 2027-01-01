import RobinMovingFrequency
import RobinLipschitzPhysicalTrace
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
set_option maxHeartbeats 1000000
theorem bounded_lipschitz_mul {X : Type*} [PseudoMetricSpace X] {f g : X→ℝ}
    {A B : ℝ≥0} (hf:LipschitzWith A f) (hg:LipschitzWith B g)
    {C D : ℝ} (hC:0≤C) (hD:0≤D)
    (hF:∀ x,|f x| ≤C) (hG:∀ x,|g x| ≤D) :
    LipschitzWith (C.toNNReal*B+D.toNNReal*A) (fun x=>f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hC,Real.coe_toNNReal _ hD,Real.dist_eq]
  have h1:=hf.dist_le_mul x y
  have h2:=hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  rw [show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have H1:=mul_le_mul (hF x) h2 (abs_nonneg _) hC
  have H2:=mul_le_mul h1 (hG y) (abs_nonneg _) (mul_nonneg A.coe_nonneg dist_nonneg)
  nlinarith
theorem abs_cos_lipschitz : LipschitzWith 1 cos := by
  rw [←lipschitzOnWith_univ]
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (𝕜:=ℝ) (f:=cos) (s:=univ)
    (fun x _=>(hasDerivAt_cos x).differentiableAt) _ (convex_univ)
  intro x _
  change ‖deriv cos x‖≤1
  rw [(hasDerivAt_cos x).deriv,Real.norm_eq_abs,abs_neg]
  exact abs_sin_le_one _
theorem moving_frequency_lipschitz {p:ℝ} (hp:0<p) :
    LipschitzOnWith (8*π).toNNReal (movingFrequency p) (Ici (1/2:ℝ)) := by
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (𝕜:=ℝ)
    (fun H hH=>(moving_frequency_derivative hp (by linarith [show 1/2≤H from hH])).differentiableAt) _ (convex_Ici _)
  intro H hH
  change ‖deriv (movingFrequency p) H‖≤_
  rw [Real.norm_eq_abs]
  change |deriv (movingFrequency p) H| ≤ ((8*π).toNNReal:ℝ)
  rw [Real.coe_toNNReal _ (by positivity)]
  exact moving_frequency_derivative_abs hp hH
#print axioms bounded_lipschitz_mul
#print axioms abs_cos_lipschitz
#print axioms moving_frequency_lipschitz
end RobinFull
