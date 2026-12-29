import ASEPActualPalmAllHorizonSecondMomentTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCountInitialMoment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (T:NNReal):
    (∫a,(actualPalmMarkedCountRegularization a T i:ℝ) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=(T:ℝ)*(p i*(1-ρ)):=by
  have H:=actualPalmMarkedCountIncrementMean ρ hρ hρ1 p hp hpos i 0 T
  rw [←H]
  apply integral_congr_ae
  filter_upwards [actualPalmMarkedCountInitialZeroAE ρ hρ hρ1 p hp] with a ha
  simp [ha]

theorem actualPalmMarkedAxisDisplacementL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (T:NNReal):
    MemLp (actualPalmMarkedAxisDisplacement k T) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have H(i:Fin 4):MemLp (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a T i:ℝ)) 2 μ:=
    (memLp_two_iff_integrable_sq (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i T).aestronglyMeasurable).mpr
      (actualPalmMarkedCountSquareIntegrable ρ hρ hρ1 p hp hpos i T)
  unfold actualPalmMarkedAxisDisplacement
  simpa only [Finset.sum_apply] using (memLp_finset_sum' (s:=Finset.univ) (f:=fun i a=>(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*(actualPalmMarkedCountRegularization a T i:ℝ)) (fun i _=>(H i).const_mul _))

theorem actualPalmMarkedCenteredDisplacementL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (T:NNReal):
    MemLp (actualPalmMarkedCenteredAxisDisplacement ρ p k T) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  exact (actualPalmMarkedAxisDisplacementL2 ρ hρ hρ1 p hp hpos k T).sub (memLp_const _)

theorem actualPalmMarkedCenteredDisplacementMeanZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (T:NNReal):
    (∫a,actualPalmMarkedCenteredAxisDisplacement ρ p k T a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  unfold actualPalmMarkedCenteredAxisDisplacement
  rw [integral_sub ((actualPalmMarkedAxisDisplacementL2 ρ hρ hρ1 p hp hpos k T).integrable (by norm_num)) (integrable_const _)]
  unfold actualPalmMarkedAxisDisplacement actualPalmTaggedVelocity
  rw [integral_finset_sum Finset.univ (fun i _=>(actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i T).const_mul _)]
  simp_rw [integral_const_mul,actualPalmMarkedCountInitialMoment ρ hρ hρ1 p hp hpos]
  simp [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
#print axioms actualPalmMarkedCountInitialMoment
#print axioms actualPalmMarkedAxisDisplacementL2
#print axioms actualPalmMarkedCenteredDisplacementL2
#print axioms actualPalmMarkedCenteredDisplacementMeanZero
end
end ASEPTwoPin
