import ASEP1DGenericAsymptoticSquareUI
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem heightOffCharacteristic_memLp (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (v:ℝ) (T:NNReal):
    MemLp (fun ω=>heightOffCharacteristicDifference S p ρ v ω T) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let c:=heightCharacteristic S ρ p
  let y:ℝ:=(v-c)*T
  let V:=heightAffineClipBox 1 y c T
  let D:=fun a=>heightAffineDifference S p ρ 1 y T a T
  let E:=fun a=>heightBoxPointError S V ρ p 1 (y+c*T) a T
  let F:=fun a=>heightBoxPointError S V ρ p 1 y a 0
  have hV0:Finset.Icc ⌊y⌋ (⌊y⌋+(1:ℤ))⊆V:=by
    have H:=heightAffineClipBox_support 1 y c T 0
    simpa [heightAffineClip] using H
  have hVT:Finset.Icc ⌊y+c*T⌋ (⌊y+c*T⌋+(1:ℤ))⊆V:=by
    have H:=heightAffineClipBox_support 1 y c T T
    simpa [heightAffineClip] using H
  have hD:=heightAffineDifference_memLp S hS ρ hρ hρ1 p hp hpos 1 (by decide) y T
  have hE:=heightBoxPointError_terminalL2 S V hS hSym ρ hρ hρ1 p hp hpos 1 (by decide) (y+c*T) hVT T
  have hF:=heightBoxPointError_terminalL2 S V hS hSym ρ hρ hρ1 p hp hpos 1 (by decide) y hV0 0
  have hDE:=((hD.sub hE.1).add hF.1)
  have he:∀a,heightOffCharacteristicDifference S p ρ v a T=D a-E a+F a:=by
    intro a
    unfold heightOffCharacteristicDifference D E F heightAffineDifference heightBoxPointError V y c
    rw [show (v-heightCharacteristic S ρ p)*T+heightCharacteristic S ρ p*T=v*T by ring]
    ring
  simpa only [he,Pi.add_apply,Pi.sub_apply] using hDE
theorem initialRaySum_zero (ρ:ℝ) (η:ℤ→Bool) (positive:Bool):initialRaySum ρ η positive 0=0:=by simp [initialRaySum]
theorem actualInitialRay_memLpFourth (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (a:ℝ) (T:NNReal):
    let X:=fun ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a T)
    MemLp X 4 (pathLaw S ρ hρ hρ1 p hp)∧
      (∫ω,(X ω)^4∂pathLaw S ρ hρ hρ1 p hp)≤3*(|a| *(T:ℝ)+1)^2:=by
  intro X
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let positive:Bool:=decide (0≤a)
  let m:=initialRayClock a T
  let F:=initialRayBlock ρ positive 0 m
  let s:ℝ:=if positive then -1 else 1
  have hs:|s|=1:=by unfold s;split_ifs <;> norm_num
  have hEq(η:ℤ→Bool):initialRaySum ρ η positive m=s*F η:=by
    have H:=initialRaySum_difference ρ η positive 0 m (zero_le _)
    rwa [initialRaySum_zero,sub_zero] at H
  have hXm:Measurable X:=(initialRaySum_measurable _ _ _).comp (envAt_measurable S 0)
  have hX4:MemLp X 4 μ:=by
    have H:=initialRayBlock_memLp ρ hρ hρ1 positive 0 m
    have h:MemLp (fun ω=>F (envAt S ω 0)) 4 μ:=by rw [←envAt_stationary S hS ρ hρ hρ1 p hp 0] at H;exact H.comp_measurePreserving ⟨envAt_measurable S 0,rfl⟩
    have h':MemLp (fun ω=>s*F (envAt S ω 0)) 4 μ:=h.const_mul s
    have e:X=(fun ω=>s*F (envAt S ω 0)):=by funext ω;exact hEq _
    rwa [e]
  refine ⟨hX4,?_⟩
  change (∫ω,(initialRaySum ρ (envAt S ω 0) positive m)^4∂μ)≤_
  rw [←integral_map (f:=fun η=>(initialRaySum ρ η positive m)^4) (envAt_measurable S 0).aemeasurable ((initialRaySum_measurable _ _ _).pow_const 4).stronglyMeasurable.aestronglyMeasurable,envAt_stationary S hS ρ hρ hρ1 p hp 0]
  simp_rw [hEq,mul_pow]
  have hs4:s^4=1:=by unfold s;split_ifs <;> norm_num
  rw [hs4]
  simp only [one_mul]
  have H:=initialRayBlock_fourth ρ hρ hρ1 positive 0 m
  rw [Nat.sub_zero] at H
  apply H.trans
  have H1:=initialRayClock_error a T
  have H2:(m:ℝ)≤|a| *(T:ℝ)+1:=by unfold m;linarith [(abs_le.mp H1).2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) H2 2) (by norm_num)
#print axioms heightOffCharacteristic_memLp
#print axioms actualInitialRay_memLpFourth
end
end ASEP1D
