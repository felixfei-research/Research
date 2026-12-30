import ASEP1DFiniteSquareIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gatedPhysicalRankFlux_sum (η:ℤ→Bool) (u z j:ℤ) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankFlux η u z F j=∑i∈physicalRankBlock u z,if i≤j then gatedPhysicalRankCorrection η u z F i else 0:=by
  unfold gatedPhysicalRankFlux gatedPhysicalRankCorrection physicalRankFlux
  split_ifs with H
  · rfl
  · simp
theorem gatedPhysicalRankFlux_sq_integral_le (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,(gatedPhysicalRankFlux η u z F j)^2 ∂palmMeasure ρ hρ hρ1)≤
      ((physicalRankBlock u z).card:ℝ)^2*∑v∈orderShiftRange z,∫η,(gatedPhysicalRankCorrection η v z F 0)^2 ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let B:=physicalRankBlock u z
  let K:=∑v∈orderShiftRange z,∫η,(gatedPhysicalRankCorrection η v z F 0)^2 ∂μ
  let f:=fun i η=>if i≤j then gatedPhysicalRankCorrection η u z F i else 0
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hM(i:ℤ)(hi:i∈B):Measurable (f i):=by unfold f;split_ifs;exact gatedPhysicalRankCorrection_measurable u z i F hF;exact measurable_const
  have hBB(i:ℤ)(hi:i∈B)(η:ℤ→Bool):|f i η|≤localRankJumpBound u z+2*C:=by
    unfold f
    split_ifs
    · exact gatedPhysicalRankCorrection_bound η u z i F C hC
    · rw [abs_zero];linarith [localRankJumpBound_nonneg u z,(abs_nonneg (F η)).trans (hC η)]
  have H:=finiteSum_integral_square_le μ B f hM (fun _=>localRankJumpBound u z+2*C) hBB
  simp_rw [gatedPhysicalRankFlux_sum]
  change (∫η,(∑i∈B,f i η)^2 ∂μ)≤(B.card:ℝ)^2*K
  apply H.trans
  calc
    _≤(B.card:ℝ)*∑i∈B,K:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      unfold f
      split_ifs
      · exact gatedPhysicalRankCorrection_sq_shiftBound ρ hρ hρ1 u z i F hF C hC
      · simp
        exact Finset.sum_nonneg fun v hv=>integral_nonneg fun _=>sq_nonneg _
    _=_:=by simp;ring
theorem actualRankFlux_sq_integral_le (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,(actualRankFlux S p F η)^2 ∂palmMeasure ρ hρ hρ1)≤
      (S.card:ℝ)*∑z∈S,(p z)^2*((orderShiftRange z).card:ℝ)*
        (∑u∈orderShiftRange z,((physicalRankBlock u z).card:ℝ)^2)*
        (∑v∈orderShiftRange z,∫η,(gatedPhysicalRankCorrection η v z F 0)^2 ∂palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  let f:=fun z η=>p z*∑u∈orderShiftRange z,gatedPhysicalRankFlux η u z F 0
  have hM(z:ℤ)(hz:z∈S):Measurable (f z):=measurable_const.mul (Finset.measurable_sum _ fun u hu=>gatedPhysicalRankFlux_measurable u z 0 F hF)
  have hB(z:ℤ)(hz:z∈S)(η:ℤ→Bool):|f z η|≤|p z| *(∑u∈orderShiftRange z,((physicalRankBlock u z).card:ℝ)*(localRankJumpBound u z+2*C)):=by
    unfold f
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu=>gatedPhysicalRankFlux_bound η u z 0 F C hC)) (abs_nonneg _)
  apply (finiteSum_integral_square_le μ S f hM _ hB).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro z hz
  let A:=orderShiftRange z
  let K:=∑v∈A,∫η,(gatedPhysicalRankCorrection η v z F 0)^2 ∂μ
  have H:=finiteSum_integral_square_le μ A (fun u η=>gatedPhysicalRankFlux η u z F 0) (fun u hu=>gatedPhysicalRankFlux_measurable u z 0 F hF)
    _ (fun u hu η=>gatedPhysicalRankFlux_bound η u z 0 F C hC)
  unfold f
  simp_rw [mul_pow]
  rw [integral_const_mul]
  calc
    _≤(p z)^2*((A.card:ℝ)*∑u∈A,∫η,(gatedPhysicalRankFlux η u z F 0)^2 ∂μ):=mul_le_mul_of_nonneg_left H (sq_nonneg _)
    _≤(p z)^2*((A.card:ℝ)*∑u∈A,((physicalRankBlock u z).card:ℝ)^2*K):=by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu=>gatedPhysicalRankFlux_sq_integral_le ρ hρ hρ1 u z 0 F hF C hC) (by positivity)) (sq_nonneg _)
    _=_:=by rw [←Finset.sum_mul];ring
#print axioms gatedPhysicalRankFlux_sum
#print axioms gatedPhysicalRankFlux_sq_integral_le
#print axioms actualRankFlux_sq_integral_le
end
end ASEP1D
