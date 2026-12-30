import ASEP1DActualRankFluxBounded
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualRankFlux_nonzero_vacancy (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S) (L:ℤ) (hL:0≤L)
    (hZ:∀z∈S,|z|≤L) (η:ℤ→Bool) (hη:labTwoSided η) (F:(ℤ→Bool)→ℝ)
    (h:actualRankFlux S p F η≠0):η∈anchorVacancySet L:=by
  by_contra! H
  apply h
  unfold actualRankFlux
  apply Finset.sum_eq_zero
  intro z hz
  have hz0:z≠0:=fun h=>hS0 (h ▸ hz)
  have HS:∑u∈orderShiftRange z,gatedPhysicalRankFlux η u z F 0=0:=by
    apply Finset.sum_eq_zero
    intro u hu
    unfold gatedPhysicalRankFlux
    split_ifs with Hgate
    · by_contra! HF
      have HGeom:=physicalRankFlux_nonzero_inside η hη u z 0 hz0 Hgate.1 Hgate.2 F HF
      have hzB:=abs_le.mp (hZ z hz)
      rw [orderPosition_zero,zero_add] at HGeom
      have h1:0≤orderPosition η 1:=by have hh:=orderPosition_strictMono η (show (0:ℤ)<1 by norm_num);rw [orderPosition_zero] at hh;omega
      apply H
      refine ⟨hη,by omega,u+z,?_,Hgate.2⟩
      rw [abs_le]
      omega
    · rfl
  rw [HS,mul_zero]
theorem probability_integral_square_bound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (f:α→ℝ) (hf:Integrable f μ) (h2:Integrable (fun x=>(f x)^2) μ):
    (∫x,f x ∂μ)^2≤∫x,(f x)^2 ∂μ:=by
  let m:=∫x,f x ∂μ
  have H:0≤∫x,(f x-m)^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have he:(fun x=>(f x-m)^2)=fun x=>(f x)^2-2*m*f x+m^2:=by funext x;ring
  rw [he] at H
  have hI:Integrable (fun x=>2*m*f x) μ:=hf.const_mul _
  have hJ:Integrable (fun x=>f x^2-2*m*f x) μ:=h2.sub hI
  have hK:Integrable (fun _ :α=>m^2) μ:=integrable_const _
  rw [integral_add hJ hK,integral_sub h2 hI,integral_const_mul,integral_const] at H
  simp [Measure.real] at H
  change 0≤(∫x,f x^2 ∂μ)-2*m*m+m^2 at H
  nlinarith
#print axioms actualRankFlux_nonzero_vacancy
#print axioms probability_integral_square_bound
end
end ASEP1D
