import ASEP1DInitialBlockPast
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem initialRayBlock_maximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r:ℕ) (hlr:l≤r) (ε:ℝ) (he:0<ε):
    (palmMeasure ρ hρ hρ1) {η|∃j:ℕ,l≤j∧j≤r∧ε< |initialRayBlock ρ positive l j η|}≤
    ENNReal.ofReal (3*((r-l:ℕ):ℝ)^2/ε^4):=by
  let μ:=palmMeasure ρ hρ hρ1
  let c:=fun j:ℕ=>max l (min r j)
  have hc:Monotone c:=fun i j hij=>max_le_max_left l (min_le_min_left r hij)
  have hcl(j:ℕ):l≤c j:=le_max_left _ _
  have hcr(j:ℕ):c j≤r:=max_le hlr (min_le_left _ _)
  let V:=fun j=>initialRayBlockSet positive l (c j)
  let ms:=fun j=>lineFinitePast (V j)
  let f:=fun j=>initialRayBlock ρ positive l (c j)
  let F:=initialRayBlock ρ positive l r
  have hms:Monotone ms:=fun i j hij=>lineFinitePast_mono (initialRayBlockSet_mono positive l (hc hij))
  have hle(j:ℕ):ms j≤(inferInstance:MeasurableSpace (ℤ→Bool)):=lineFinitePast_le _
  have had(j:ℕ):@StronglyMeasurable _ ℝ _ (ms j) (f j):=lineFinitePast_function _ _ (initialRayBlock_measurable _ _ _ _) (initialRayBlock_support _ _ _ _)
  have hM(j:ℕ)(B:Set (ℤ→Bool))(hB:@MeasurableSet _ (ms j) B):(∫η in B,F η-f j η∂μ)=0:=
    initialRayBlock_pastZero ρ hρ hρ1 positive l (c j) r (hcl j) (hcr j) B hB
  have H:=asepGenericL4CountableTimeMaximal μ ms hms hle f F (initialRayBlock_measurable _ _ _ _).stronglyMeasurable
    (fun j=>initialRayBlock_memLp ρ hρ hρ1 positive l (c j)) (initialRayBlock_memLp ρ hρ hρ1 positive l r) had hM ε he id
  apply le_trans (measure_mono (t:={η|∃j:ℕ,ε< |f (id j) η|}) ?_) (H.trans ?_)
  · rintro η ⟨j,hj1,hj2,hj⟩
    refine ⟨j,?_⟩
    change ε< |initialRayBlock ρ positive l (c j) η|
    simpa [c,min_eq_right hj2,max_eq_right hj1] using hj
  · apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (initialRayBlock_fourth ρ hρ hρ1 positive l r) (by positivity)
theorem initialRayDifference_maximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r:ℕ) (hlr:l≤r) (ε:ℝ) (he:0<ε):
    (palmMeasure ρ hρ hρ1) {η|∃j:ℕ,l≤j∧j≤r∧ε< |initialRaySum ρ η positive j-initialRaySum ρ η positive l|}≤
    ENNReal.ofReal (3*((r-l:ℕ):ℝ)^2/ε^4):=by
  apply le_trans (measure_mono (t:={η|∃j:ℕ,l≤j∧j≤r∧ε< |initialRayBlock ρ positive l j η|}) ?_) (initialRayBlock_maximal ρ hρ hρ1 positive l r hlr ε he)
  rintro η ⟨j,hj1,hj2,hj⟩
  rw [initialRaySum_difference ρ η positive l j hj1,abs_mul] at hj
  have H:|(if positive then -1 else 1:ℝ)|=1:=by split_ifs <;> norm_num
  rw [H,one_mul] at hj
  exact ⟨j,hj1,hj2,hj⟩
#print axioms initialRayBlock_maximal
#print axioms initialRayDifference_maximal
end
end ASEP1D
