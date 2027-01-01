import RobinDirichletAbsolute
import RobinLocalPDEPositive
import RobinGenericSimpleSpectrum
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
theorem robin_dirichlet_local_eigen (K : CenteredRegion dim) {μ : ℝ} (hμ : 0<μ)
    (u : robinDirichletSpace K) (hu : endoGram (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) u=μ•u) :
    LocalInteriorEigen K (μ⁻¹-1) u.val := by
  intro φ hφ hC hD
  let w : robinDirichletSpace K:=⟨H1SmoothValue K.region φ hφ,interior_smooth_trace_zero K hφ hD⟩
  have H:=endo_gram_inner (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) w u
  rw [hu] at H
  change ⟪w.val.val, μ•u.val.val⟫_ℝ=⟪H1Mass K.region w.val,H1Mass K.region u.val⟫_ℝ at H
  rw [real_inner_smul_right,real_inner_comm u.val.val w.val.val,real_inner_comm (H1Mass K.region u.val) (H1Mass K.region w.val)] at H
  change μ*(⟪H1Mass K.region u.val,H1Mass K.region w.val⟫_ℝ+
    ∑ i : Fin dim,⟪partialMap K.region.carrier i u.val.val,partialMap K.region.carrier i w.val.val⟫_ℝ)=
      ⟪H1Mass K.region u.val,H1Mass K.region w.val⟫_ℝ at H
  change (∑ i : Fin dim,⟪partialMap K.region.carrier i u.val.val,partialMap K.region.carrier i w.val.val⟫_ℝ)=(μ⁻¹-1)*⟪H1Mass K.region u.val,H1Mass K.region w.val⟫_ℝ
  apply mul_left_cancel₀ hμ.ne'
  rw [←mul_assoc,mul_sub,mul_inv_cancel₀ hμ.ne',mul_one]
  linarith
#print axioms robin_dirichlet_local_eigen
end RobinFull
