import RobinThinReflectionInvolution
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
theorem inner_eq_of_clm_mass_norm {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A B : H→L[ℝ]F)
    (h : ∀ x,‖A x‖^2=‖B x‖^2) (x y : H) : ⟪A x,A y⟫_ℝ=⟪B x,B y⟫_ℝ := by
  have H:=h (x+y)
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,h x,h y] at H
  linarith
theorem thin_reflect_mass_inner (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u v : H1 (thinPhysicalRegion k D ε hD hε)) :
    ⟪H1Mass (thinPhysicalRegion k D ε hD hε) (thinReflectH1 k D ε hD hε u),H1Mass (thinPhysicalRegion k D ε hD hε) (thinReflectH1 k D ε hD hε v)⟫_ℝ=⟪H1Mass (thinPhysicalRegion k D ε hD hε) u,H1Mass (thinPhysicalRegion k D ε hD hε) v⟫_ℝ := by
  let K:=thinPhysicalRegion k D ε hD hε
  let P:=thinReflectPull k D ε hD hε
  have hp (v : BulkL2 K.carrier) : ‖P v‖^2=‖(ContinuousLinearMap.id ℝ (BulkL2 K.carrier)) v‖^2 :=
    thin_reflect_pull_norm_sq k hD hε v
  have H : ⟪P (H1Mass K u),P (H1Mass K v)⟫_ℝ=⟪H1Mass K u,H1Mass K v⟫_ℝ :=
    inner_eq_of_clm_mass_norm P (ContinuousLinearMap.id ℝ (BulkL2 K.carrier)) hp _ _
  rw [thin_reflect_H1_mass k hD hε u,thin_reflect_H1_mass k hD hε v]
  exact H

#print axioms thin_reflect_mass_inner
end RobinFull
