import ASEP1DTerminalHeightComponentsL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem initialRayBlock_second (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r:ℕ):
    (∫η,(initialRayBlock ρ positive l r η)^2∂palmMeasure ρ hρ hρ1)=ρ*(1-ρ)*((r-l:ℕ):ℝ):=by
  have H:=labLinearCenteredVariance ρ hρ hρ1 (initialRayBlockSet positive l r) (fun _=>1)
  simpa [initialRayBlock,initialRayBlock_card] using H
theorem actualInitialRayDifference_second (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (positive:Bool) (l r:ℕ) (hlr:l≤r):
    (∫ω,(initialRaySum ρ (envAt S ω 0) positive r-initialRaySum ρ (envAt S ω 0) positive l)^2∂pathLaw S ρ hρ hρ1 p hp)=ρ*(1-ρ)*((r-l:ℕ):ℝ):=by
  rw [←integral_map (f:=fun η=>(initialRaySum ρ η positive r-initialRaySum ρ η positive l)^2) (envAt_measurable S 0).aemeasurable (((initialRaySum_measurable _ _ _).sub (initialRaySum_measurable _ _ _)).pow_const 2).stronglyMeasurable.aestronglyMeasurable,
    envAt_stationary S hS ρ hρ hρ1 p hp 0]
  simp_rw [initialRaySum_difference ρ _ positive l r hlr,mul_pow]
  have hS:(if positive then -1 else 1:ℝ)^2=1:=by cases positive <;> norm_num
  simp only [hS,one_mul]
  exact initialRayBlock_second ρ hρ hρ1 positive l r
theorem actualInitialRay_second (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (positive:Bool) (r:ℕ):
    (∫ω,(initialRaySum ρ (envAt S ω 0) positive r)^2∂pathLaw S ρ hρ hρ1 p hp)=ρ*(1-ρ)*(r:ℝ):=by
  simpa [initialRaySum_zero] using actualInitialRayDifference_second S hS ρ hρ hρ1 p hp positive 0 r (zero_le _)
#print axioms initialRayBlock_second
#print axioms actualInitialRayDifference_second
#print axioms actualInitialRay_second
end
end ASEP1D
