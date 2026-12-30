import ASEP1DHeightAffinePath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightBoxDerivativeWeight_measurable (N:ℕ) (k:ℤ):Measurable (fun y:ℝ=>heightBoxDerivativeWeight N y k):=by
  unfold heightBoxDerivativeWeight
  apply Measurable.ite
  · have hm:Measurable (fun y:ℝ=>⌊y⌋):=(Int.floor_mono (R:=ℝ)).measurable
    exact (measurableSet_lt hm measurable_const).inter (measurableSet_le measurable_const (hm.add measurable_const))
  · exact measurable_const
  · exact measurable_const
theorem heightBoxWeight_measurable (N:ℕ) (k:ℤ):Measurable (fun y:ℝ=>heightBoxWeight N y k):=by
  unfold heightBoxWeight
  exact ((heightClip_lipschitz.continuous.measurable.comp (by fun_prop)).sub
    (heightClip_lipschitz.continuous.measurable.comp (by fun_prop))).div_const _
theorem heightBoxDerivativeWeight_bound (N:ℕ) (y:ℝ) (k:ℤ):|heightBoxDerivativeWeight N y k|≤1/(N:ℝ):=by
  unfold heightBoxDerivativeWeight
  split_ifs
  · rw [abs_of_nonneg (by positivity:0≤(1:ℝ)/N)]
  · rw [abs_zero];positivity
theorem heightAffine_occ_measurable (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    Measurable (fun v:ℝ=>actualLabOccupation S a v.toNNReal):=by
  have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
  have hState:= (actualLabOccupation_jointMeasurable S).comp hMap
  change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
  exact hState.comp (show Measurable Real.toNNReal by fun_prop)
def heightAffineQuadratic (S V:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s:ℝ):ℝ:=
  labAlignedQuadraticFlux V S p (heightBoxWeight N (y+c*s)) ρ (actualLabOccupation S a s.toNNReal)
def heightAffineLinear (S V:Finset ℤ) (ρ:ℝ) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s:ℝ):ℝ:=
  c*(∑k∈V,heightBoxDerivativeWeight N (y+c*s) k*labCenteredOcc ρ (actualLabOccupation S a s.toNNReal) k)
theorem heightAffineQuadratic_measurable (S V:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):Measurable (heightAffineQuadratic S V p ρ N y c a):=by
  unfold heightAffineQuadratic labAlignedQuadraticFlux
  apply Finset.measurable_sum
  intro z hz
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k hk
  exact (((heightBoxWeight_measurable N k).comp (by fun_prop)).mul
    ((labCenteredOcc_measurable ρ k).comp (heightAffine_occ_measurable S a))).mul
    ((labCenteredOcc_measurable ρ (k+z)).comp (heightAffine_occ_measurable S a))
theorem heightAffineLinear_measurable (S V:Finset ℤ) (ρ:ℝ) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):Measurable (heightAffineLinear S V ρ N y c a):=by
  unfold heightAffineLinear
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k hk
  exact ((heightBoxDerivativeWeight_measurable N k).comp (by fun_prop)).mul
    ((labCenteredOcc_measurable ρ k).comp (heightAffine_occ_measurable S a))
theorem heightAffineQuadratic_bound (S V:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s:ℝ):
    |heightAffineQuadratic S V p ρ N y c a s|≤∑z∈S,|p z*(z:ℝ)| * ((V.card:ℝ)/N) :=by
  unfold heightAffineQuadratic labAlignedQuadraticFlux
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑_k∈V,(1:ℝ)/N:=by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul,abs_mul,abs_of_nonneg (heightBoxWeight_nonneg N _ _)]
      exact ((mul_le_of_le_one_right (mul_nonneg (heightBoxWeight_nonneg N _ _) (abs_nonneg _)) (labCenteredOcc_bound ρ hρ hρ1 _ (k+z))).trans
        (mul_le_of_le_one_right (heightBoxWeight_nonneg N _ _) (labCenteredOcc_bound ρ hρ hρ1 _ k))).trans
        (heightBoxWeight_le N _ _)
    _ = _:=by simp [div_eq_mul_inv]
theorem heightAffineLinear_bound (S V:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s:ℝ):
    |heightAffineLinear S V ρ N y c a s|≤|c| *((V.card:ℝ)/N):=by
  unfold heightAffineLinear
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑_k∈V,(1:ℝ)/N:=by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (labCenteredOcc_bound ρ hρ hρ1 _ k)).trans (heightBoxDerivativeWeight_bound N _ _)
    _ = _:=by simp [div_eq_mul_inv]
#print axioms heightAffineQuadratic_measurable
#print axioms heightAffineQuadratic_bound
#print axioms heightAffineLinear_measurable
#print axioms heightAffineLinear_bound
end
end ASEP1D
