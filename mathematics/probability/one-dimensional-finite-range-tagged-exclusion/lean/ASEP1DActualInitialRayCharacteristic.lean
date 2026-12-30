import ASEP1DInitialRayJointCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3200000
def initialRayPhaseInput (ρ a:ℝ) (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (n:ℕ) (η:ℤ→Bool):ℝ:=
  (n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(initialRaySum ρ η (decide (0≤a)) (initialRayClock a (((n^2:ℕ):NNReal)*t (i+1)))-
      initialRaySum ρ η (decide (0≤a)) (initialRayClock a (((n^2:ℕ):NNReal)*t i))))
theorem initialRaySum_measurable (ρ:ℝ) (positive:Bool) (m:ℕ):Measurable (fun η=>initialRaySum ρ η positive m):=by
  unfold initialRaySum
  exact measurable_const.mul (Finset.measurable_sum _ fun j _=>labCenteredOcc_measurable ρ _)
theorem initialRayPhaseInput_measurable (ρ a:ℝ) (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (n:ℕ):
    Measurable (initialRayPhaseInput ρ a M k t n):=by
  unfold initialRayPhaseInput
  exact measurable_const.mul (Finset.measurable_sum _ fun i _=>measurable_const.mul ((initialRaySum_measurable _ _ _).sub (initialRaySum_measurable _ _ _)))
def actualInitialRayPhase (S:Finset ℤ) (ρ a:ℝ) (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (n:ℕ)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℂ:=
  asepCharacteristicPhase (initialRayPhaseInput ρ a M k t n (envAt S ω 0))
theorem actualInitialRayPhase_adapted (S:Finset ℤ) (ρ a:ℝ) (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (n:ℕ):
    @StronglyMeasurable _ ℂ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) (actualInitialRayPhase S ρ a M k t n):=by
  have H:=lineObserved_adapted true S 0
  have hE:@Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) _ (fun ω=>envAt S ω 0):=by simpa [lineObserved] using H
  exact (asepCharacteristicPhaseContinuous.measurable.comp ((initialRayPhaseInput_measurable ρ a M k t n).comp hE)).stronglyMeasurable
theorem actualInitialRayPhase_norm (S:Finset ℤ) (ρ a:ℝ) (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (n:ℕ) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    ‖actualInitialRayPhase S ρ a M k t n ω‖=1:=asepCharacteristicPhaseNorm _
theorem actualInitialRayPhase_limit (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (a:ℝ) (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (ht:Monotone t):
    Tendsto (fun n:ℕ=>∫ω,actualInitialRayPhase S ρ a M k t n ω∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (Real.exp (-(ρ*(1-ρ)/2)*(∑i∈Finset.range M,|a| *((t (i+1):ℝ)-(t i:ℝ))*(k i)^2)):ℂ)):=by
  have H:=initialRayJointCharacteristic_limit ρ hρ hρ1 a (decide (0≤a)) M k t ht
  have h(n:ℕ):(∫ω,actualInitialRayPhase S ρ a M k t n ω∂pathLaw S ρ hρ hρ1 p hp)=
      ∫η,asepCharacteristicPhase (initialRayPhaseInput ρ a M k t n η)∂palmMeasure ρ hρ hρ1:=by
    unfold actualInitialRayPhase
    rw [←integral_map (f:=fun η=>asepCharacteristicPhase (initialRayPhaseInput ρ a M k t n η)) (envAt_measurable S 0).aemeasurable (asepCharacteristicPhaseContinuous.measurable.comp (initialRayPhaseInput_measurable ρ a M k t n)).stronglyMeasurable.aestronglyMeasurable,envAt_stationary S hS ρ hρ hρ1 p hp 0]
  simp_rw [h]
  exact H
theorem actualInitialRayHeight_AE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ℝ):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
    |actualCenteredHeight S ρ p ω ⌊a*(t:ℝ)⌋ 0-initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)|≤1:=by
  filter_upwards [initialHeightRay_AE S hS ρ hρ hρ1 p hp] with ω h
  intro t
  have H:=h (⌊a*(t:ℝ)⌋:ℤ)
  unfold initialRayClock
  by_cases ha:0≤a
  · rw [initialHeightRay_eq_positive _ _ _ (Int.floor_nonneg.mpr (mul_nonneg ha (NNReal.coe_nonneg _)))] at H
    simpa [ha] using H
  · have ht:⌊a*(t:ℝ)⌋≤0:=by have J:=Int.floor_le_floor (show a*(t:ℝ)≤0 from mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (NNReal.coe_nonneg _));simpa using J
    rw [initialHeightRay_eq_negative _ _ _ ht] at H
    simpa [ha] using H
#print axioms initialRaySum_measurable
#print axioms initialRayPhaseInput_measurable
#print axioms actualInitialRayPhase_adapted
#print axioms actualInitialRayPhase_norm
#print axioms actualInitialRayPhase_limit
#print axioms actualInitialRayHeight_AE
end
end ASEP1D
