import ASEP1DLabBlockQuadraticConditional
import ASEP1DReadyStratumGeometricTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labOccReal_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ):
    (∫η,labOccReal η x ∂palmMeasure ρ hρ hρ1)=ρ:=by
  let A:={η:ℤ→Bool|η x=true}
  have hA:MeasurableSet A:=(show Measurable (fun η:ℤ→Bool=>η x) from measurable_pi_apply x) (measurableSet_singleton true)
  have he:(fun η:ℤ→Bool=>labOccReal η x)=A.indicator (fun _=>(1:ℝ)):=by ext η;unfold labOccReal A;cases h:η x<;>simp [h]
  have H:=finiteOccupiedMass ρ hρ hρ1 ({x}:Finset ℤ)
  have h:{η:ℤ→Bool|∀y∈({x}:Finset ℤ),η y=true}=A:=by ext η;simp [A]
  rw [h,Finset.card_singleton,pow_one] at H
  rw [he,integral_indicator hA,integral_const]
  simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,H,ENNReal.toReal_ofReal hρ.le]
theorem labCenteredOcc_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ):
    (∫η,labCenteredOcc ρ η x ∂palmMeasure ρ hρ hρ1)=0:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hI:Integrable (fun η=>labOccReal η x) μ:=Integrable.of_bound (labOccReal_measurable x).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun η=>by simpa only [Real.norm_eq_abs] using labOccReal_bound η x)
  unfold labCenteredOcc
  rw [integral_sub hI (integrable_const ρ),labOccReal_mean ρ hρ hρ1 x,integral_const]
  simp
theorem labCenteredOcc_sq_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ):
    (∫η,labCenteredOcc ρ η x ^ 2 ∂palmMeasure ρ hρ hρ1)=ρ*(1-ρ):=by
  let μ:=palmMeasure ρ hρ hρ1
  have hI:Integrable (fun η=>labOccReal η x) μ:=Integrable.of_bound (labOccReal_measurable x).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun η=>by simpa only [Real.norm_eq_abs] using labOccReal_bound η x)
  have H:(fun η=>labCenteredOcc ρ η x ^ 2)=(fun η=>labOccReal η x-2*ρ*labOccReal η x+ρ^2):=by
    funext η;unfold labCenteredOcc;nlinarith [labOccReal_sq η x]
  rw [H]
  change (∫η,((fun η=>labOccReal η x)-(fun η=>2*ρ*labOccReal η x)) η+ρ^2 ∂μ)=_
  rw [integral_add (hI.sub (hI.const_mul (2*ρ))) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub hI (hI.const_mul _),integral_const_mul,labOccReal_mean ρ hρ hρ1 x,integral_const]
  rw [show μ.real Set.univ=1 by unfold μ Measure.real; simp,one_smul]
  ring
#print axioms labOccReal_mean
#print axioms labCenteredOcc_mean
#print axioms labCenteredOcc_sq_mean
end
end ASEP1D
