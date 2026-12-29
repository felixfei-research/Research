import ASEPActualPalmMarkedSliceFunctional
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def actualPalmMarkedCountIndicator (A:Set ActualPalmCountRegister):actualPalmMarkedSupClosure:=
  actualPalmMarkedSlice A (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)

theorem actualPalmMarkedCountIndicatorApply (A:Set ActualPalmCountRegister) (u:ActualPalmMarkedState):
    (actualPalmMarkedCountIndicator A).1 u=if u.2∈A then 1 else 0:=by
  unfold actualPalmMarkedCountIndicator
  change actualPalmMarkedSliceBounded A (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩).1 u=_
  rw [actualPalmMarkedSliceBoundedApply,actualPalmCylinderIndicatorApply]
  simp

theorem actualPalmMarkedSliceMass (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (A:Set ActualPalmCountRegister):
    actualPalmMarkedSliceMeasure p hp t ht u A univ=
      ENNReal.ofReal ((actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountIndicator A)).1 u).re:=by
  have h:ActualPalmCylinderSet (univ:Set ActualPalmConfig):=⟨∅,fun _ _ _=>Iff.rfl⟩
  unfold actualPalmMarkedSliceMeasure
  rw [actualPalmPositiveMeasureCylinder _ _ _ h]
  unfold actualPalmPositiveContent
  rw [dif_pos h]
  rfl

theorem actualPalmMarkedCountTailBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (N:ℕ):
    ((actualPalmMarkedInfiniteSupSemigroup p hp t ht
      (actualPalmMarkedCountIndicator {c|N≤∑i:Fin 4,c i})).1 u).re≤
      Real.exp ((∑i:Fin 4,p i)*t)*((2:ℝ)^N)⁻¹*(actualPalmMarkedCountExp u).re:=by
  let F:=actualPalmMarkedCountIndicator {c|N≤∑i:Fin 4,c i}
  let d:=((2:ℝ)^N)⁻¹
  have hd:0≤d:=by positivity
  have hF:∀z,(F.1 z).re≤d*(actualPalmMarkedCountExp z).re:=by
    intro z
    unfold F
    rw [actualPalmMarkedCountIndicatorApply]
    split_ifs with h
    · rw [Complex.one_re]
      change 1≤((2:ℝ)^N)⁻¹*(2:ℝ)^(∑i:Fin 4,z.2 i)
      have hpos:0<(2:ℝ)^N:=by positivity
      rw [←div_eq_inv_mul,le_div_iff₀ hpos,one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [Complex.zero_re]
      change 0≤((2:ℝ)^N)⁻¹*(2:ℝ)^actualPalmMarkedTotalCount z
      positivity
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have H':=Complex.continuous_re.continuousAt.tendsto.comp H
  apply le_of_tendsto H'
  filter_upwards with n
  change ((actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1) u).re≤_
  rw [actualPalmMarkedBoundedFiniteSemigroupApply]
  exact actualPalmMarkedPoissonCountDomination p hp _ F.1 ‖F.1‖ (lp.norm_apply_le_norm (by simp) F.1) d hd hF t ht u

#print axioms actualPalmMarkedCountIndicatorApply
#print axioms actualPalmMarkedSliceMass
#print axioms actualPalmMarkedCountTailBound
end
end ASEPTwoPin
