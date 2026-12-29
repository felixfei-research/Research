import ASEPFiniteRangeMarkedSliceFunctional
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def asepFiniteRangeMarkedCountIndicator (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)):(asepFiniteRangeMarkedSupClosure D):=
  asepFiniteRangeMarkedSlice D A (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)

theorem asepFiniteRangeMarkedCountIndicatorApply (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedCountIndicator D A).1 u=if u.2∈A then 1 else 0:=by
  unfold asepFiniteRangeMarkedCountIndicator
  change asepFiniteRangeMarkedSliceBounded D A (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩).1 u=_
  rw [asepFiniteRangeMarkedSliceBoundedApply,actualPalmCylinderIndicatorApply]
  simp

theorem asepFiniteRangeMarkedSliceMass (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (A:Set (ASEPFiniteRangeCountRegister D)):
    asepFiniteRangeMarkedSliceMeasure D p hp t ht u A univ=
      ENNReal.ofReal ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountIndicator D A)).1 u).re:=by
  have h:ActualPalmCylinderSet (univ:Set ActualPalmConfig):=⟨∅,fun _ _ _=>Iff.rfl⟩
  unfold asepFiniteRangeMarkedSliceMeasure
  rw [actualPalmPositiveMeasureCylinder _ _ _ h]
  unfold actualPalmPositiveContent
  rw [dif_pos h]
  rfl

theorem asepFiniteRangeMarkedCountTailBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (N:ℕ):
    ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht
      (asepFiniteRangeMarkedCountIndicator D {c|N≤∑i:{z:Site // z∈D},c i})).1 u).re≤
      Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re:=by
  let F:=asepFiniteRangeMarkedCountIndicator D {c|N≤∑i:{z:Site // z∈D},c i}
  let d:=((2:ℝ)^N)⁻¹
  have hd:0≤d:=by positivity
  have hF:∀z,(F.1 z).re≤d*(asepFiniteRangeMarkedCountExp D z).re:=by
    intro z
    unfold F
    rw [asepFiniteRangeMarkedCountIndicatorApply]
    split_ifs with h
    · rw [Complex.one_re]
      change 1≤((2:ℝ)^N)⁻¹*(2:ℝ)^(∑i:{z:Site // z∈D},z.2 i)
      have hpos:0<(2:ℝ)^N:=by positivity
      rw [←div_eq_inv_mul,le_div_iff₀ hpos,one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [Complex.zero_re]
      change 0≤((2:ℝ)^N)⁻¹*(2:ℝ)^asepFiniteRangeMarkedTotalCount D z
      positivity
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have H':=Complex.continuous_re.continuousAt.tendsto.comp H
  apply le_of_tendsto H'
  filter_upwards with n
  change ((asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1) u).re≤_
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
  exact asepFiniteRangeMarkedPoissonCountDomination D p hp _ F.1 ‖F.1‖ (lp.norm_apply_le_norm (by simp) F.1) d hd hF t ht u

#print axioms asepFiniteRangeMarkedCountIndicatorApply
#print axioms asepFiniteRangeMarkedSliceMass
#print axioms asepFiniteRangeMarkedCountTailBound
end
end ASEPTwoPin
