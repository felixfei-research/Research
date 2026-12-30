import ASEP1DHeightBoxTimePrimitive
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightStepIntegral (g:ℝ→ℝ) (v T:ℝ) (hv:0≤v) (hT:v≤T):
    (∫s in 0..T,if v≤s then g s else 0)=∫s in v..T,g s:=by
  have hne:∀ᵐx∂(volume:Measure ℝ),x≠v:=by rw [ae_iff];simp
  have he:(∫s in 0..T,if v≤s then g s else 0)=∫s in 0..T,(Ioi v).indicator g s:=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with x hx hx'
    by_cases h:v≤x
    · rw [if_pos h,Set.indicator_of_mem (s:=Ioi v) (lt_of_le_of_ne h (Ne.symm hx))]
    · rw [if_neg h,Set.indicator_of_notMem (s:=Ioi v) (fun hx=>h (le_of_lt hx))]
  rw [he,intervalIntegral.integral_of_le (hv.trans hT),integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,Set.inter_comm,Set.Ioc_inter_Ioi,max_eq_right hv,
    intervalIntegral.integral_of_le hT]
theorem heightStepIntegral_mul (g:ℝ→ℝ) (v T j:ℝ) (hv:0≤v) (hT:v≤T):
    (∫s in 0..T,g s*(if v≤s then j else 0))=j*(∫s in v..T,g s):=by
  have he:(fun s=>g s*(if v≤s then j else 0))=(fun s=>j*(if v≤s then g s else 0)):=by
    funext s;split_ifs <;> ring
  rw [he,intervalIntegral.integral_const_mul,heightStepIntegral g v T hv hT]
theorem heightStep_productIdentity (w g:ℝ→ℝ) (hg:Measurable g) (B:ℝ) (hB:∀x,|g x|≤B)
    (T:ℝ) (hT:0≤T) (J:Finset NNReal) (hJ:∀v∈J,(v:ℝ)≤T) (j:NNReal→ℝ) (C:ℝ)
    (hprim:∀a b,(∫s in a..b,g s)=w b-w a):
    w T*(C+∑v∈J,j v)-w 0*C=
      (∑v∈J,w v*j v)+(∫s in 0..T,g s*(C+∑v∈J,if (v:ℝ)≤s then j v else 0)):=by
  have hI:IntervalIntegrable (fun s=>g s*C) volume 0 T:=
    (heightBounded_intervalIntegrable g hg B hB 0 T).mul_const C
  have hI'(v:NNReal):IntervalIntegrable (fun s=>g s*(if (v:ℝ)≤s then j v else 0)) volume 0 T:=by
    apply heightBounded_intervalIntegrable _ (hg.mul (Measurable.ite measurableSet_Ici measurable_const measurable_const)) (B*|j v|)
    intro s
    rw [abs_mul]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hB s) (abs_nonneg _)
    · rw [abs_zero,mul_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hB 0)) (abs_nonneg _)
  have he:(fun s=>g s*(C+∑v∈J,if (v:ℝ)≤s then j v else 0))=(fun s=>g s*C+∑v∈J,g s*(if (v:ℝ)≤s then j v else 0)):=by
    funext s;rw [mul_add,Finset.mul_sum]
  have hsum:IntervalIntegrable (fun s=>∑v∈J,g s*(if (v:ℝ)≤s then j v else 0)) volume 0 T:=by
    convert IntervalIntegrable.sum J (fun v hv=>hI' v) using 1;ext s;simp
  rw [he,intervalIntegral.integral_add hI hsum,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_finset_sum (fun v hv=>hI' v),hprim]
  have H(v:NNReal)(hv:v∈J): (∫s in 0..T,g s*(if (v:ℝ)≤s then j v else 0))=j v*(w T-w v):=by
    rw [heightStepIntegral_mul g v T (j v) (NNReal.coe_nonneg _) (hJ v hv),hprim]
  rw [Finset.sum_congr rfl H, mul_add,Finset.mul_sum]
  have H'(v:NNReal)(hv:v∈J): w v*j v+j v*(w T-w v)=w T*j v:=by ring
  have HH:(∑v∈J,w v*j v)+(∑v∈J,j v*(w T-w v))=∑v∈J,w T*j v:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl H'
  linarith [HH]
#print axioms heightStepIntegral
#print axioms heightStep_productIdentity
end
end ASEP1D
