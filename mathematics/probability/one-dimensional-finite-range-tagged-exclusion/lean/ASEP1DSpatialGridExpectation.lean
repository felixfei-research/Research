import ASEP1DSpatialGridIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem spatialMax_gridExpected {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (X:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (B:ℝ) (hB0:0≤B) (hB:∀i a,|X i a|≤B)
    (V:ℝ) (hV:0≤V) (hVar:∀n,(∫a,(spatialPartial X n a)^2∂μ)≤V*(n:ℝ)) (N K:ℕ) (hK:0<K):
    (∫a,spatialMax X N a∂μ)≤((K+1:ℕ):ℝ)*Real.sqrt (V*((N+K:ℕ):ℝ))+((N/K+1:ℕ):ℝ)*B:=by
  let m:=N/K+1
  have hI(n:ℕ):Integrable (fun a=>|spatialPartial X n a|) μ:=Integrable.of_bound (continuous_abs.measurable.comp (spatialPartial_measurable X hX n)).aestronglyMeasurable ((n:ℝ)*B) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_abs];exact spatialPartial_absBound X B hB n a)
  have hMax:Integrable (spatialMax X N) μ:=Integrable.of_bound (spatialMax_measurable X hX N).aestronglyMeasurable ((N:ℝ)*B) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact spatialMax_absBound X B hB hB0 N a)
  have hSum:Integrable (fun a=>∑k∈Finset.range (K+1),|spatialPartial X (k*m) a|) μ:=integrable_finset_sum _ (fun k hk=>hI _)
  have H:=integral_mono hMax (hSum.add (integrable_const ((m:ℝ)*B))) (fun a=>spatialMax_gridBound X B hB hB0 N K hK a)
  simp only [Pi.add_apply] at H
  rw [integral_add hSum (integrable_const _),integral_finset_sum _ (fun k hk=>hI _),integral_const] at H
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at H
  refine H.trans (add_le_add_right ?_ _)
  calc
    _≤∑k∈Finset.range (K+1),Real.sqrt (V*((N+K:ℕ):ℝ)):=by
      apply Finset.sum_le_sum
      intro k hk
      refine (spatialPartial_expectedAbs μ X hX B hB V hV hVar _).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hV))
      have hk':k≤K:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have H1:k*m≤K*m:=Nat.mul_le_mul_right m hk'
      have H2:K*m≤N+K:=by
        dsimp [m]
        rw [Nat.mul_add,Nat.mul_one]
        have := Nat.div_mul_le_self N K
        rw [Nat.mul_comm] at this
        omega
      exact_mod_cast H1.trans H2
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
#print axioms spatialMax_gridExpected
end
end ASEP1D
