import ASEP1DLabPieceStepState
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labInterval_clipIndicator (s u t:NNReal) (hsu:s≤u) (f:ℝ→ℝ):
    (∫v in (0:ℝ)..(t:ℝ),(Ioc (s:ℝ) (u:ℝ)).indicator f v)=
      ∫v in (s:ℝ)..(labTimeClip s u t:ℝ),f v:=by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,Set.Ioc_inter_Ioc,max_eq_left (NNReal.coe_nonneg s)]
  by_cases ht:t≤s
  · rw [labTimeClip_below _ _ _ ht,intervalIntegral.integral_same,Ioc_eq_empty_of_le ((min_le_right _ _).trans (NNReal.coe_le_coe.mpr ht)),Measure.restrict_empty,integral_zero_measure]
  · have hs:s≤t:=le_of_not_ge ht
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (labTimeClip_bounds s u hsu t).1)]
    unfold labTimeClip
    rw [max_eq_right (le_min hs hsu)]
    push_cast
    rw [min_comm]
theorem labPieceActual_stepIntegral (S:Finset ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    labPieceActual S F τ n t a=∫v in (0:ℝ)..(t:ℝ),labPieceStepState τ n F v (actualLabOccupation S a v.toNNReal):=by
  unfold labPieceActual labPieceStepState
  let f:=fun i (v:ℝ)=>F i (actualLabOccupation S a v.toNNReal)
  let g:=fun i (v:ℝ)=>(Ioc (τ i:ℝ) (τ (i+1):ℝ)).indicator (f i) v
  have hg(i:ℕ):IntervalIntegrable (g i) volume 0 (t:ℝ):=by
    have hf:=labActualInterval_integrable S (F i) (hF i) (C i) (hC i) a 0 t
    simp only [NNReal.coe_zero] at hf
    exact ⟨hf.1.indicator measurableSet_Ioc,hf.2.indicator measurableSet_Ioc⟩
  have he:∀(i:ℕ)(v:ℝ),g i v=(if v∈Ioc (τ i:ℝ) (τ (i+1):ℝ) then F i (actualLabOccupation S a v.toNNReal) else 0):=by
    intro i v;unfold g f;by_cases hv:v∈Ioc (τ i:ℝ) (τ (i+1):ℝ)<;>simp [hv]
  simp_rw [←he]
  change (∑i∈Finset.range n,∫v in (τ i:ℝ)..(labTimeClip (τ i) (τ (i+1)) t:ℝ),f i v)=(∫v in 0..(t:ℝ),∑i∈Finset.range n,g i v)
  rw [intervalIntegral.integral_finset_sum (fun i _=>hg i)]
  exact Finset.sum_congr rfl fun i hi=>(labInterval_clipIndicator (τ i) (τ (i+1)) t (hτ (Nat.le_succ i)) (f i)).symm
#print axioms labInterval_clipIndicator
#print axioms labPieceActual_stepIntegral
end
end ASEP1D
