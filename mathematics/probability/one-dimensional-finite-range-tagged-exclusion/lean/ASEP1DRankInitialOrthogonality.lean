import ASEP1DActualInitialRayCovariance
import ASEP1DActualRankJointInitialCharacteristicGeneral
import ASEPActualPalmPastMultiplierOrthogonality
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem initialRaySum_abs_le (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (η:ℤ→Bool) (positive:Bool) (m:ℕ):
    |initialRaySum ρ η positive m|≤(m:ℝ):=by
  unfold initialRaySum
  rw [abs_mul]
  have H:|if positive then (-1:ℝ) else 1|=1:=by cases positive<;>norm_num
  rw [H,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑j∈Finset.range m,(1:ℝ):=Finset.sum_le_sum fun j hj=>labCenteredOcc_bound ρ hρ hρ1 η _
    _=_:=by simp
theorem rankMartingale_initialRay_orthogonal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hN:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) N)
    (hN0:∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,N 0 ω=0)
    (a:ℝ) (s t:NNReal):
    (∫ω,N s ω*initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let I:=fun ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
  have H:=lineObserved_adapted true S 0
  have hEnv:@Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) _ (fun ω=>envAt S ω 0):=by simpa [lineObserved] using H
  have hI:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) I:=((initialRaySum_measurable _ _ _).comp hEnv).stronglyMeasurable
  have hE:∀B:Set _,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B→∫ω in B,N s ω∂μ=0:=by
    intro B hB
    rw [hN.2.2 0 s (zero_le _) B hB,←integral_zero]
    exact integral_congr_ae (ae_restrict_of_ae hN0)
  have H:=actualPalmBoundedPastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE _ 0) μ (N s) (hN.2.1 s) hE I hI (initialRayClock a t:ℝ) (Nat.cast_nonneg _)
    (Eventually.of_forall fun ω=>initialRaySum_abs_le ρ hρ hρ1 _ _ _)
  simpa [I,mul_comm] using H
#print axioms initialRaySum_abs_le
#print axioms rankMartingale_initialRay_orthogonal
end
end ASEP1D
