import ASEP1DHeightBoxSpatialSlope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightRawBase (S:Finset ℤ) (ρ:ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (k:ℤ):ℝ:=
  -(labIntervalCount S a 0 k 0:ℝ)+ρ*k
def heightRawStep (S:Finset ℤ) (ρ:ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (J:Finset NNReal) (k:ℤ) (s:ℝ):ℝ:=
  heightRawBase S ρ a k+∑v∈J,if (v:ℝ)≤s then (currentAt S a v k:ℝ) else 0
theorem heightRawStep_physical (S V:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (hF:∀t:NNReal,(labFieldJumpTimes S (labCurrentSupport S V) a t).Finite)
    (hc:∀k t,(cutCrossingTimes S a k t).Finite) (T t:NNReal) (ht:t≤T) (k:ℤ) (hk:k∈V):
    heightRawStep S ρ a (hF T).toFinset k t=
      actualCenteredHeight S ρ p a k t+ρ*taggedVelocity S ρ p*t:=by
  unfold heightRawStep heightRawBase actualCenteredHeight actualAnchoredCurrent
  push_cast
  rw [heightBox_currentAt_representation S V a hF hc T t ht k hk]
  push_cast
  simp only [NNReal.coe_le_coe]
  ring
theorem heightRawStep_measurable (S:Finset ℤ) (ρ:ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (J:Finset NNReal) (k:ℤ):
    Measurable (heightRawStep S ρ a J k):=by
  unfold heightRawStep
  exact measurable_const.add (Finset.measurable_sum _ fun v hv=>Measurable.ite measurableSet_Ici measurable_const measurable_const)
theorem heightRawStep_bound (S:Finset ℤ) (ρ:ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (J:Finset NNReal) (k:ℤ) (s:ℝ):
    |heightRawStep S ρ a J k s|≤|heightRawBase S ρ a k|+∑v∈J,|(currentAt S a v k:ℝ)|:=by
  unfold heightRawStep
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  split_ifs
  · rfl
  · simp
theorem heightRawStep_slopeIntegrable (S:Finset ℤ) (ρ:ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (J:Finset NNReal) (k:ℤ) (N:ℕ) (y c T:ℝ):
    IntervalIntegrable (fun s=>heightBoxTimeSlope N (y+c*s) c k*heightRawStep S ρ a J k s) volume 0 T:=by
  apply heightBounded_intervalIntegrable _ ((heightBoxTimeSlope_measurable N y c k).mul (heightRawStep_measurable S ρ a J k))
    (2*|c|/N*(|heightRawBase S ρ a k|+∑v∈J,|(currentAt S a v k:ℝ)|))
  intro s
  rw [abs_mul]
  exact mul_le_mul (heightBoxTimeSlope_bound N (y+c*s) c k) (heightRawStep_bound S ρ a J k s) (abs_nonneg _) (by positivity)
theorem heightBoxPath_rawIdentity (S V:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (hF:∀t:NNReal,(labFieldJumpTimes S (labCurrentSupport S V) a t).Finite)
    (hc:∀k t,(cutCrossingTimes S a k t).Finite) (T:NNReal):
    (∑k∈V,heightBoxWeight N (y+c*T) k*heightRawStep S ρ a (hF T).toFinset k T)-
      (∑k∈V,heightBoxWeight N y k*heightRawBase S ρ a k)=
    labMovingFieldTotal S (labCurrentSupport S V) (heightMovingField S V N (fun t=>y+c*t)) a T+
      (∫s in 0..(T:ℝ),∑k∈V,heightBoxTimeSlope N (y+c*s) c k*heightRawStep S ρ a (hF T).toFinset k s):=by
  let J:=(hF T).toFinset
  have hJ:∀v∈J,(v:ℝ)≤T:=fun v hv=>NNReal.coe_le_coe.mpr ((Set.Finite.mem_toFinset _).mp hv).2.1
  have H(k:ℤ)(hk:k∈V):heightBoxWeight N (y+c*T) k*heightRawStep S ρ a J k T-heightBoxWeight N y k*heightRawBase S ρ a k=
      (∑v∈J,heightBoxWeight N (y+c*v) k*(currentAt S a v k:ℝ))+
      (∫s in 0..(T:ℝ),heightBoxTimeSlope N (y+c*s) c k*heightRawStep S ρ a J k s):=by
    have hh:=heightStep_productIdentity (fun s=>heightBoxWeight N (y+c*s) k) (fun s=>heightBoxTimeSlope N (y+c*s) c k)
      (heightBoxTimeSlope_measurable N y c k) (2*|c|/N) (fun s=>heightBoxTimeSlope_bound N (y+c*s) c k)
      T (NNReal.coe_nonneg _) J hJ (fun v=>currentAt S a v k) (heightRawBase S ρ a k) (heightBoxTimeSlope_integral N y c k)
    have he:heightRawStep S ρ a J k T=heightRawBase S ρ a k+∑v∈J,(currentAt S a v k:ℝ):=by
      unfold heightRawStep
      congr 1
      exact Finset.sum_congr rfl fun v hv=>if_pos (hJ v hv)
    rw [he]
    simpa [heightRawStep] using hh
  rw [←Finset.sum_sub_distrib,Finset.sum_congr rfl H,Finset.sum_add_distrib, heightBox_movingJumpTotal_expand S V N (fun t=>y+c*t) a T (hF T),
    intervalIntegral.integral_finset_sum (fun k hk=>heightRawStep_slopeIntegrable S ρ a J k N y c T)]
#print axioms heightRawStep_physical
#print axioms heightBoxPath_rawIdentity
end
end ASEP1D
