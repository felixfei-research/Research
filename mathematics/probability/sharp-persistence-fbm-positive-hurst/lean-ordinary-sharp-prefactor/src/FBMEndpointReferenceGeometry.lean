import FBMEndpointRecode

/-!
The complete Gaussian endpoint reference frame on the existing white
channels. It adjoins the old slow heads and the true normalized new
slow innovations to all normalized diagonal fast modes. The covariance
of the original endpoint law is not replaced by this reference frame;
its likelihood is computed relative to it.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

theorem oldFast_written_backward (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (k : Channel) :
    aggregateFast H k.1 k.2 0 =
      Real.sqrt (1-(fastEndpointR H s k.2)^2) • fastBackwardUnit H s k +
      fastEndpointR H s k.2 • aggregateFast H k.1 k.2 s := by
  have hr : 0 < fastEndpointR H s k.2 := fastEndpointR_pos H s k.2
  have hr1 : fastEndpointR H s k.2 < 1 := fastEndpointR_lt_one H hs k.2
  have hq : 0 < 1-(fastEndpointR H s k.2)^2 :=
    sub_pos.2 (by simpa only [one_pow] using (sq_lt_sq₀ hr.le zero_le_one).2 hr1)
  have hRoot := (Real.sqrt_pos.2 hq).ne'
  rw [fastBackwardUnit,smul_smul,mul_inv_cancel₀ hRoot,one_smul,fastBackwardResidual,sub_add_cancel]

def slowReferenceVector (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (k : Bool × Bool) :
    WhiteChannels :=
  if k.1 then regressionInnovationUnit H hs k.2 else aggregateU H k.2 0

theorem slowReferenceVector_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) : Orthonormal ℝ (slowReferenceVector H hs) := by
  have h := orthonormal_iff_ite.mp (fullRegressionVector_orthonormal H hs hN)
  apply orthonormal_iff_ite.mpr
  rintro ⟨a,i⟩ ⟨c,j⟩
  cases a <;> cases c
  · simpa [slowReferenceVector,fullRegressionVector,regressionVector] using
      h (.inl (.inl (.inl i))) (.inl (.inl (.inl j)))
  · simpa [slowReferenceVector,fullRegressionVector,regressionVector] using
      h (.inl (.inl (.inl i))) (.inr j)
  · simpa [slowReferenceVector,fullRegressionVector,regressionVector] using
      h (.inr i) (.inl (.inl (.inl j)))
  · simpa [slowReferenceVector,fullRegressionVector,regressionVector] using
      h (.inr i) (.inr j)

theorem slowReferenceVector_orthogonal_newFast (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool × Bool) (k : Channel) :
    ⟪slowReferenceVector H hs i,aggregateFast H k.1 k.2 s⟫_ℝ = 0 := by
  rcases i with ⟨e,i⟩
  cases e
  · exact aggregateU_fast_zero_later H i k.1 k.2 hs.le
  · have h := orthonormal_iff_ite.mp (fullRegressionVector_orthonormal H hs hN)
    simpa [slowReferenceVector,fullRegressionVector,regressionVector] using
      h (.inr i) (.inl (.inl (.inr k)))

theorem slowReferenceVector_orthogonal_oldFast (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool × Bool) (k : Channel) :
    ⟪slowReferenceVector H hs i,aggregateFast H k.1 k.2 0⟫_ℝ = 0 := by
  rcases i with ⟨e,i⟩
  cases e
  · exact aggregateU_fast_zero_later H i k.1 k.2 le_rfl
  · have h := orthonormal_iff_ite.mp (fullRegressionVector_orthonormal H hs hN)
    have hb : ⟪slowReferenceVector H hs (true,i),fastBackwardUnit H s k⟫_ℝ = 0 := by
      simpa [slowReferenceVector,fullRegressionVector,regressionVector] using
        h (.inr i) (.inl (.inr k))
    rw [oldFast_written_backward H hs k,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,hb,slowReferenceVector_orthogonal_newFast H hs hN]
    simp

theorem slowReferenceVector_orthogonal_fastDiag (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool × Bool) (k : FastDiagonalIndex) :
    ⟪slowReferenceVector H hs i,fastDiagNormalized H s k⟫_ℝ = 0 := by
  rcases k with ⟨e,k⟩
  cases e <;>
    simp [fastDiagNormalized,fastDiagVector,fastEndpointMinus,fastEndpointPlus,real_inner_smul_right,
      inner_add_right,inner_sub_right,slowReferenceVector_orthogonal_oldFast H hs hN,
      slowReferenceVector_orthogonal_newFast H hs hN]

def endpointReferenceVector (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    FastDiagonalIndex ⊕ (Bool × Bool) → WhiteChannels :=
  Sum.elim (fastDiagNormalized H s) (slowReferenceVector H hs)

theorem endpointReferenceVector_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) : Orthonormal ℝ (endpointReferenceVector H hs) := by
  rw [orthonormal_iff_ite]
  rintro (k|i) (l|j)
  · simpa [endpointReferenceVector] using (orthonormal_iff_ite.mp (fastDiagNormalized_orthonormal H hs)) k l
  · rw [real_inner_comm]
    simpa [endpointReferenceVector] using slowReferenceVector_orthogonal_fastDiag H hs hN j k
  · simpa [endpointReferenceVector] using slowReferenceVector_orthogonal_fastDiag H hs hN i l
  · simpa [endpointReferenceVector] using
      (orthonormal_iff_ite.mp (slowReferenceVector_orthonormal H hs hN)) i j

#print axioms endpointReferenceVector_orthonormal
#print axioms oldFast_written_backward

end PositiveHurstFBM
