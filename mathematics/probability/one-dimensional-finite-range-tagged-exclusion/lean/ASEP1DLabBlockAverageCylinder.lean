import ASEP1DLabBlockCenterActualDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labBlockAverageCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ):LineCylinderSpace:=
  ((V.card:ℝ)*((V.card:ℝ)-1))⁻¹ • ∑x∈V,∑y∈V.erase x,labQuadraticCylinder ρ hρ hρ1 x y
theorem labBlockAverageCylinder_apply (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (η:ℤ→Bool):
    (labBlockAverageCylinder ρ hρ hρ1 V).1 η=labBlockQuadraticAverage ρ V η:=by
  unfold labBlockAverageCylinder labBlockQuadraticAverage
  simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,Submodule.coe_sum,Finset.sum_apply]
  change ((V.card:ℝ)*((V.card:ℝ)-1))⁻¹*(∑x∈V,∑y∈V.erase x,labCenteredOcc ρ η x*labCenteredOcc ρ η y)=_
  ring
theorem labBlockAverageCylinder_support (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ):
    orderCylinderSupport V (labBlockAverageCylinder ρ hρ hρ1 V).1:=by
  intro η ξ h
  rw [labBlockAverageCylinder_apply,labBlockAverageCylinder_apply]
  unfold labBlockQuadraticAverage
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  unfold labCenteredOcc labOccReal
  rw [h x hx,h y (Finset.mem_erase.mp hy).2]
theorem labCenteredOcc_pair_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (i j:ℤ) (hij:i≠j):
    (∫η,labCenteredOcc ρ η i*labCenteredOcc ρ η j ∂palmMeasure ρ hρ hρ1)=0:=by
  have H:=lineCylinder_disjointIndep ρ hρ hρ1 {i} {j} (by simp [hij.symm]) _ _ (labCenteredOcc_measurable ρ i) (labCenteredOcc_measurable ρ j) (labCenteredOcc_support ρ i) (labCenteredOcc_support ρ j)
  rw [indepFun_integral_mul_real _ _ _ (labCenteredOcc_measurable ρ i) (labCenteredOcc_measurable ρ j) H,labCenteredOcc_mean ρ hρ hρ1 i,zero_mul]
theorem labBlockAverageCylinder_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ):
    (∫η,(labBlockAverageCylinder ρ hρ hρ1 V).1 η ∂palmMeasure ρ hρ hρ1)=0:=by
  rw [show (labBlockAverageCylinder ρ hρ hρ1 V).1=labBlockQuadraticAverage ρ V from funext (labBlockAverageCylinder_apply ρ hρ hρ1 V)]
  unfold labBlockQuadraticAverage
  rw [integral_div,integral_finset_sum _ (fun x hx=>integrable_finset_sum _ (fun y hy=>by
    have H:=labBlockPairWeighted_integrable ρ hρ hρ1 V x y (fun _=>1) measurable_const 1 (by norm_num) (by simp)
    simpa only [one_mul] using H))]
  have h(x:ℤ)(hx:x∈V):(∫η,∑y∈V.erase x,labCenteredOcc ρ η x*labCenteredOcc ρ η y ∂palmMeasure ρ hρ hρ1)=0:=by
    rw [integral_finset_sum _ (fun y hy=>by
      have H:=labBlockPairWeighted_integrable ρ hρ hρ1 V x y (fun _=>1) measurable_const 1 (by norm_num) (by simp)
      simpa only [one_mul] using H)]
    exact Finset.sum_eq_zero fun y hy=>labCenteredOcc_pair_mean ρ hρ hρ1 x y (Finset.mem_erase.mp hy).1.symm
  rw [Finset.sum_eq_zero h,zero_div]
theorem labBlockAverageCylinder_normSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (hV:2≤V.card):
    ‖lineCylinderToLp ρ hρ hρ1 (labBlockAverageCylinder ρ hρ hρ1 V)‖^2=
      2*(ρ*(1-ρ))^2/((V.card:ℝ)*((V.card:ℝ)-1)):=by
  rw [lineCylinderLp_normSq]
  simp_rw [labBlockAverageCylinder_apply]
  exact labBlockQuadraticAverage_sq_mean ρ hρ hρ1 V hV
#print axioms labBlockAverageCylinder_apply
#print axioms labBlockAverageCylinder_support
#print axioms labCenteredOcc_pair_mean
#print axioms labBlockAverageCylinder_mean
#print axioms labBlockAverageCylinder_normSq
end
end ASEP1D
