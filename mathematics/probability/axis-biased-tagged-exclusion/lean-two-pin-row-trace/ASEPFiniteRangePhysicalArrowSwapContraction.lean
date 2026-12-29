import ASEPFiniteRangePhysicalSwapEnergyBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeSupL2NormMonotone (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F H:actualPalmCylinderSupClosure)
    (h:∀η,‖(F:ActualPalmBoundedObservable) η‖≤‖(H:ActualPalmBoundedObservable) η‖):
    ‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖≤‖actualPalmSupClosureL2Map ρ hρ hρ1 H‖:=by
  have hP:∀η,0≤(((actualPalmSupNormSquare H-actualPalmSupNormSquare F:actualPalmCylinderSupClosure):ActualPalmBoundedObservable) η).re:=by
    intro η
    change 0≤(((‖(H:ActualPalmBoundedObservable) η‖^2:ℝ):ℂ)-((‖(F:ActualPalmBoundedObservable) η‖^2:ℝ):ℂ)).re
    simp only [Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h η) 2)
  have H0:=actualPalmSupMeanPositive ρ hρ hρ1 _ hP
  rw [map_sub,Complex.sub_re,actualPalmSupMeanNormSquare,actualPalmSupMeanNormSquare] at H0
  nlinarith [norm_nonneg (actualPalmSupClosureL2Map ρ hρ hρ1 F),norm_nonneg (actualPalmSupClosureL2Map ρ hρ hρ1 H)]

theorem asepFiniteRangePhysicalArrowSwapContraction (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (x:Site):
    let f:=actualPalmCylinderLp V g hG
    let d:=actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)
    ‖d‖≤‖actualCloudPermutationLp (Equiv.swap (squeezeSite x) (squeezeSite (x+z))) f-f‖:=by
  intro f d
  let s:=Real.sqrt (ρ*(1-ρ))
  let e:=Equiv.swap (squeezeSite x) (squeezeSite (x+z))
  let F:=actualPalmSupCylinderClosedVector ρ s V g
  let H:=actualPalmSupCylinderClosedVector ρ s (V.map e.toEmbedding) (actualCloudPermutation e g)-F
  let D:=asepFiniteRangeSupArrowDifference V (actualCylinderEval ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (z,some x)
  have hP:∀η,‖(D:ActualPalmBoundedObservable) η‖≤‖(H:ActualPalmBoundedObservable) η‖:=by
    intro η
    change ‖actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (z,some x) η)-actualCylinderEval ρ s V g η‖≤
      ‖actualCylinderEval ρ s (V.map e.toEmbedding) (actualCloudPermutation e g) η-actualCylinderEval ρ s V g η‖
    rw [actualCylinderPermutationEval ρ s V e g η]
    unfold asepFiniteRangeArrowUpdate
    split_ifs with h
    · rfl
    · simp
  have h:=asepFiniteRangeSupL2NormMonotone ρ hρ hρ1 D H hP
  rw [asepFiniteRangeArrowBulkL2Coefficient ρ hρ hρ1 V g hG z x] at h
  unfold H at h
  rw [map_sub,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualCylinderPermutationSupport V e g hG),
     actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG] at h
  have H0:actualPalmCylinderLp (V.map e.toEmbedding) (actualCloudPermutation e g) (actualCylinderPermutationSupport V e g hG)=actualCloudPermutationLp e f:=by
    apply lp.ext;rfl
  rw [H0] at h
  exact h

#print axioms asepFiniteRangeSupL2NormMonotone
#print axioms asepFiniteRangePhysicalArrowSwapContraction
end
end ASEPTwoPin
