import ASEP1DLabGeneratingBlockMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labTimeClip (s u t:NNReal):NNReal:=max s (min t u)
theorem labTimeClip_bounds (s u:NNReal) (h:s≤u) (t:NNReal):s≤labTimeClip s u t∧labTimeClip s u t≤u:=by
  unfold labTimeClip
  exact ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩
theorem labTimeClip_below (s u t:NNReal) (h:t≤s):labTimeClip s u t=s:=by unfold labTimeClip;exact max_eq_left ((min_le_left _ _).trans h)
theorem labTimeClip_above (s u t:NNReal) (h:s≤u) (ht:u≤t):labTimeClip s u t=u:=by unfold labTimeClip;rw [min_eq_right ht,max_eq_right h]
theorem labTimeClip_middle (s u t:NNReal) (hs:s≤t) (ht:t≤u):labTimeClip s u t=t:=by unfold labTimeClip;rw [min_eq_left ht,max_eq_right hs]
theorem labTrajectoryIntegral_self (s:NNReal) (F:(ℤ→Bool)→ℝ) (a:LabTrajectory):labTrajectoryIntegral s s F a=0:=by
  unfold labTrajectoryIntegral
  have h:(fun n=>labQuadIntegral s s n F a)=fun _=>0:=by funext n;simp [labQuadIntegral]
  rw [h,Filter.limsup_const]
theorem labForwardResidual_self (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (s:NNReal) (a:LabTrajectory):labForwardResidual S p R L F s s a=0:=by simp [labForwardResidual,labTrajectoryIntegral_self]
theorem labBackwardResidual_self (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (s:NNReal) (a:LabTrajectory):labBackwardResidual S p R L F s s a=0:=by simp [labBackwardResidual,labTrajectoryIntegral_self]
def labPieceForward (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:LabTrajectory):ℝ:=
  ∑i∈Finset.range n,labForwardResidual S p (R i) L (F i) (τ i) (labTimeClip (τ i) (τ (i+1)) t) a
def labPieceBackward (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:LabTrajectory):ℝ:=
  ∑i∈Finset.range n,labBackwardResidual S p (R i) L (F i) (labTimeClip (τ i) (τ (i+1)) t) (τ (i+1)) a
theorem labPieceForward_past (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i))
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal):
    @Measurable _ _ (labPast t) _ (labPieceForward S p R L F τ n t):=by
  letI:MeasurableSpace LabTrajectory:=labPast t
  unfold labPieceForward
  apply Finset.measurable_sum _ 
  intro i hi
  by_cases ht:t≤τ i
  · have he:labForwardResidual S p (R i) L (F i) (τ i) (labTimeClip (τ i) (τ (i+1)) t)=fun _=>0:=by
      funext a
      rw [labTimeClip_below _ _ _ ht,labForwardResidual_self]
    rw [he]
    exact measurable_const
  · have ht':τ i≤t:=le_of_not_ge ht
    have hclip:labTimeClip (τ i) (τ (i+1)) t≤t:=max_le ht' (min_le_left _ _)
    exact (labForwardResidual_past S p (R i) L (F i) (hF i) (τ i) _ (labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _).1).mono (labPast_mono hclip) le_rfl
theorem labPieceBackward_future (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i))
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal):
    @Measurable _ _ (labFuture t) _ (labPieceBackward S p R L F τ n t):=by
  letI:MeasurableSpace LabTrajectory:=labFuture t
  unfold labPieceBackward
  apply Finset.measurable_sum _
  intro i hi
  by_cases ht:τ (i+1)≤t
  · have he:labBackwardResidual S p (R i) L (F i) (labTimeClip (τ i) (τ (i+1)) t) (τ (i+1))=fun _=>0:=by
      funext a
      rw [labTimeClip_above _ _ _ (hτ (Nat.le_succ i)) ht,labBackwardResidual_self]
    rw [he]
    exact measurable_const
  · have ht':t≤τ (i+1):=le_of_not_ge ht
    have hclip:t≤labTimeClip (τ i) (τ (i+1)) t:=by unfold labTimeClip;rw [min_eq_left ht'];exact le_max_right _ _
    exact (labBackwardResidual_future S p (R i) L (F i) (hF i) _ (τ (i+1)) (labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _).2).mono (labFuture_anti hclip) le_rfl
#print axioms labTimeClip_bounds
#print axioms labTimeClip_below
#print axioms labTimeClip_above
#print axioms labTimeClip_middle
#print axioms labTrajectoryIntegral_self
#print axioms labForwardResidual_self
#print axioms labBackwardResidual_self
#print axioms labPieceForward_past
#print axioms labPieceBackward_future
end
end ASEP1D
