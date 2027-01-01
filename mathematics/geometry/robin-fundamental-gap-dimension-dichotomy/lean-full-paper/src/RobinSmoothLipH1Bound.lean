import RobinLipschitzPhysicalLift
import RobinUniformLpReadout
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1200000
theorem smooth_lipschitz_H1_uniform (K : Region 2) (f : ℕ→Point 2→ℝ)
    (hf : ∀ n,ContDiff ℝ 1 (f n)) {L : ℝ≥0} (hL : ∀ n,LipschitzWith L (f n))
    {C : ℝ} (hC : 0≤C) (hB : ∀ n z,z∈K.carrier→|f n z| ≤C) :
    ∃ M : ℝ,∀ n,‖H1SmoothValue K (f n) (hf n)‖≤M := by
  let μ:=BulkMeasure K.carrier
  let A:ℝ:=(measureUnivNNReal μ:ℝ)^((2:ENNReal).toReal⁻¹)
  have hA:0≤A:=by positivity
  refine ⟨A*(C+2*L),fun n=>?_⟩
  let u:=H1SmoothValue K (f n) (hf n)
  have hM : ‖H1Mass K u‖≤A*C := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [H1_smooth_mass_ae K (f n) (hf n),ae_restrict_mem K.open_carrier.measurableSet] with z hz hZ
    rw [hz,Real.norm_eq_abs]
    exact hB n z hZ
  have hP (i:Fin 2):‖partialMap K.carrier i u.val‖≤A*L := by
    apply Lp.norm_le_of_ae_bound L.coe_nonneg
    filter_upwards [H1_smooth_partial_ae K (f n) (hf n) i] with z hz
    rw [hz]
    have H:=((hf n).differentiable (by norm_num) z).hasFDerivAt.le_of_lipschitz (hL n)
    unfold bulkPartial
    exact ((fderiv ℝ (f n) z).le_opNorm _).trans (by simpa using H)
  have hN:=bulk_graph_norm_sq K.carrier u.val
  rw [Fin.sum_univ_two] at hN
  change ‖u‖^2=‖H1Mass K u‖^2+(‖partialMap K.carrier 0 u.val‖^2+‖partialMap K.carrier 1 u.val‖^2) at hN
  have h1:=pow_le_pow_left₀ (norm_nonneg _) hM 2
  have h2:=pow_le_pow_left₀ (norm_nonneg _) (hP 0) 2
  have h3:=pow_le_pow_left₀ (norm_nonneg _) (hP 1) 2
  have hR : 0≤A*(C+2*L):=by positivity
  apply (sq_le_sq₀ (norm_nonneg u) hR).mp
  change ‖u‖^2≤_
  nlinarith [sq_nonneg (A*(L:ℝ)),mul_nonneg (mul_nonneg hA hC) (mul_nonneg hA L.coe_nonneg)]
#print axioms smooth_lipschitz_H1_uniform
end RobinFull
