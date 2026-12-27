import ScottContinuousDensityScaling
import ScottTagGraphApproxConverse

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap FourierTransform
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1000000

/-- Actual free operator graph gives radian spectral data directly
through the Fourier unitary, with no L¹ cutoff/graph assumptions. -/
theorem actual_radian_graph_spectral (v:(B).domain):
    let F:=actualFourierUnitary (v:L)
    let A:=radianAmplitude F
    MemLp A 2 volume ∧ MemLp (lapAmp A) 2 volume ∧
    (∫ k:Space 3,‖A k‖^2)=(radianScale^3)⁻¹*‖(v:L)‖^2 ∧
    (∫ k:Space 3,lapAmp A k^2)=(radianScale^3)⁻¹*‖B v‖^2 ∧
    (∀ x:Space 3,fourierSynthesis A x=actualTagContinuousRep v x):=by
  intro F A
  let T:=actualFourierUnitary (B v)
  have hP:=radianScale_pos
  have hM:∀ᵐ k ∂(volume:Measure (Space 3)),‖T k‖=radianScale^2*lapAmp F k:=by
    filter_upwards [actual_free_kinetic_fourier_graph v] with k hk
    change T k=kineticWeight k • F k at hk
    rw [hk,norm_smul,Real.norm_of_nonneg (kinetic_weight_nonnegative k),kineticWeight,lapAmp,radianScale]
    ring
  have hMq:∀ᵐ k ∂(volume:Measure (Space 3)),
      ‖T (radianScale⁻¹ • k)‖=radianScale^2*lapAmp F (radianScale⁻¹ • k):=by
    have hq:Measure.QuasiMeasurePreserving (affineCoordinate radianScale⁻¹ (0:Space 3))
      (volume:Measure (Space 3)) volume:=affine_coordinate_quasi (inv_pos.mpr hP) _
    simpa [affineCoordinate] using hq.ae (p:=fun k=>‖T k‖=radianScale^2*lapAmp F k) hM
  have hFG:MemLp (fun k:Space 3=>F (radianScale⁻¹ • k)) 2 volume:=by
    simpa [affineCoordinate] using affine_l2_mem (inv_pos.mpr hP) (0:Space 3) F
  have hFT:MemLp (fun k:Space 3=>T (radianScale⁻¹ • k)) 2 volume:=by
    simpa [affineCoordinate] using affine_l2_mem (inv_pos.mpr hP) (0:Space 3) T
  have hA:MemLp A 2 volume:=hFG.const_smul _
  have hLeq:lapAmp A=ᵐ[volume] fun k:Space 3=>(radianScale^3)⁻¹*‖T (radianScale⁻¹ • k)‖:=by
    filter_upwards [hMq] with k hk
    change lapAmp (radianAmplitude F) k=_
    rw [radianLap_norm,←hk]
  have hLA:MemLp (lapAmp A) 2 volume:=(hFT.norm.const_mul _).ae_eq hLeq.symm
  have hf : (∫ k:Space 3,‖F k‖^2)=‖(v:L)‖^2:=by
    rw [←l2_norm_sq_physical _ (Lp.memLp F),Lp.toLp_coeFn]
    exact congrArg (fun r:ℝ=>r^2) ((actualFourierUnitary (H:=H) (d:=3)).norm_map (v:L))
  have ht : (∫ k:Space 3,‖T k‖^2)=‖B v‖^2:=by
    rw [←l2_norm_sq_physical _ (Lp.memLp T),Lp.toLp_coeFn]
    exact congrArg (fun r:ℝ=>r^2) ((actualFourierUnitary (H:=H) (d:=3)).norm_map (B v))
  refine ⟨hA,hLA,?_,?_,?_⟩
  · change (∫ k:Space 3,‖radianAmplitude F k‖^2)=_
    simp_rw [radianAmplitude_norm,mul_pow]
    rw [integral_const_mul,radian_change_volume (fun w=>‖F w‖^2),smul_eq_mul,hf]
    field_simp [hP.ne']
  · have hLeq':(fun k=>lapAmp A k^2)=ᵐ[volume] fun k:Space 3=>((radianScale^3)⁻¹*‖T (radianScale⁻¹ • k)‖)^2:=
      hLeq.mono (fun k hk=>congrArg (fun r:ℝ=>r^2) hk)
    rw [integral_congr_ae hLeq']
    simp_rw [mul_pow]
    rw [integral_const_mul,radian_change_volume (fun w=>‖T w‖^2),smul_eq_mul,ht]
    field_simp [hP.ne']
  · intro x
    exact radian_fourier_synthesis F x

end
end ScottKinetic
#print axioms ScottKinetic.actual_radian_graph_spectral
