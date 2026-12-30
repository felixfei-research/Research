import ASEP1DSpatialGridBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem spatialPartial_measurable {α:Type*} [MeasurableSpace α] (X:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (n:ℕ):
    Measurable (spatialPartial X n):=Finset.measurable_sum _ (fun i hi=>hX i)
theorem spatialMax_measurable {α:Type*} [MeasurableSpace α] (X:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (N:ℕ):
    Measurable (spatialMax X N):=by
  unfold spatialMax
  have H:=Finset.measurable_sup' (s:=Finset.range (N+1)) (by simp) (f:=fun i a=>|spatialPartial X i a|) (fun i hi=>continuous_abs.measurable.comp (spatialPartial_measurable X hX i))
  convert H using 1
  funext a
  rw [Finset.sup'_apply]
theorem spatialMax_nonneg {α:Type*} (X:ℕ→α→ℝ) (N:ℕ) (a:α):0≤spatialMax X N a:=by
  unfold spatialMax
  exact (abs_nonneg _).trans (Finset.le_sup' (f:=fun n=>|spatialPartial X n a|) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
theorem spatialMax_absBound {α:Type*} (X:ℕ→α→ℝ) (B:ℝ) (hB:∀i a,|X i a|≤B) (hB0:0≤B) (N:ℕ) (a:α):
    |spatialMax X N a|≤(N:ℝ)*B:=by
  rw [abs_of_nonneg (spatialMax_nonneg X N a)]
  unfold spatialMax
  apply Finset.sup'_le
  intro n hn
  exact (spatialPartial_absBound X B hB n a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hB0)
theorem spatialPartial_expectedAbs {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (X:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (B:ℝ) (hB:∀i a,|X i a|≤B)
    (V:ℝ) (hV:0≤V) (hVar:∀n,(∫a,(spatialPartial X n a)^2∂μ)≤V*(n:ℝ)) (n:ℕ):
    (∫a,|spatialPartial X n a|∂μ)≤Real.sqrt (V*(n:ℝ)):=by
  have hLp:MemLp (fun a=>|spatialPartial X n a|) 2 μ:=MemLp.of_bound (continuous_abs.measurable.comp (spatialPartial_measurable X hX n)).aestronglyMeasurable ((n:ℝ)*B) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_abs];exact spatialPartial_absBound X B hB n a)
  have H:=integral_square_mass_bound μ _ hLp
  simp only [sq_abs,Measure.real,measure_univ,ENNReal.toReal_one,one_mul] at H
  exact (Real.le_sqrt (integral_nonneg fun _=>abs_nonneg _) (mul_nonneg hV (Nat.cast_nonneg _))).2 (H.trans (hVar n))
#print axioms spatialPartial_measurable
#print axioms spatialMax_measurable
#print axioms spatialMax_nonneg
#print axioms spatialMax_absBound
#print axioms spatialPartial_expectedAbs
end
end ASEP1D
