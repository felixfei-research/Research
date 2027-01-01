import RobinPlanarSimpleGap
import RobinPhysicalEigenMinmax
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
set_option maxHeartbeats 900000
theorem prefix_top_unique (J : H→L[ℝ]F) (P : EndoEigenPrefix J 1) (Q : EndoEigenPrefix J 2) :
    P.μ 0=Q.μ 0 := by
  have hP:=P.maximal 0 (Q.v 0) (fun j hj=>False.elim (by omega))
  have hQ:=Q.maximal 0 (P.v 0) (fun j hj=>False.elim (by omega))
  rw [endo_gram_eigen_mass J (Q.eigen 0),Q.orthonormal.norm_eq_one 0] at hP
  rw [endo_gram_eigen_mass J (P.eigen 0),P.orthonormal.norm_eq_one 0] at hQ
  exact le_antisymm (by simpa using hQ) (by simpa using hP)
theorem robin_planar_strict_actual_gap (K : CenteredRegion 2) {β : ℝ} (hβ : 0≤β) :
    0<robinEigenvalue K β 1-robinEigenvalue K β 0 := by
  let P:=robinEigenPrefix K β 1
  let Q:=robinEigenPrefix K β 2
  have h:=prefix_top_unique (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) P Q
  have hQ:=robin_actual_prefix_top_gap K hβ Q
  change 0<(Q.μ 1)⁻¹-1-((P.μ 0)⁻¹-1)
  rw [h]
  have H:=(inv_lt_inv₀ (Q.pos 0) (Q.pos 1)).2 hQ
  linarith
#print axioms prefix_top_unique
#print axioms robin_planar_strict_actual_gap
end RobinFull
