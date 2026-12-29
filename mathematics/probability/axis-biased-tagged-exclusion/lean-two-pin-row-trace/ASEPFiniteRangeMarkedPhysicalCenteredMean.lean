import ASEPFiniteRangeMarkedPhysicalDisplacementIdentity
import ASEPFiniteRangeMarkedStationaryCountMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCountInitialMoment (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (i:{z:Site // z∈D}) (T:NNReal):
    (∫a,(asepFiniteRangeMarkedCountRegularization D a T i:ℝ) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=(T:ℝ)*(p i*(1-ρ)):=by
  have H:=asepFiniteRangeMarkedCountIncrementMean D hD ρ hρ hρ1 p hp i 0 T
  rw [←H]
  apply integral_congr_ae
  filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p hp] with a ha
  simp [ha]

theorem asepFiniteRangeMarkedAxisDisplacementL2 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (k:Fin 2) (T:NNReal):
    MemLp (asepFiniteRangeMarkedAxisDisplacement D k T) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have H(i:{z:Site // z∈D}):MemLp (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a T i:ℝ)) 2 μ:=
    (memLp_two_iff_integrable_sq (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i T).aestronglyMeasurable).mpr
      (asepFiniteRangeMarkedCountSquareIntegrable D ρ hρ hρ1 p hp i T)
  unfold asepFiniteRangeMarkedAxisDisplacement
  convert (memLp_finset_sum' (s:=Finset.univ) (f:=fun i a=>(actualPalmSiteAxis k i.val:ℝ)*(asepFiniteRangeMarkedCountRegularization D a T i:ℝ)) (fun i _=>(H i).const_mul _)) using 1
  funext a
  simp only [Finset.sum_apply]

theorem asepFiniteRangeMarkedCenteredDisplacementL2 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (k:Fin 2) (T:NNReal):
    MemLp (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  exact (asepFiniteRangeMarkedAxisDisplacementL2 D hD ρ hρ hρ1 p hp k T).sub (memLp_const _)

theorem asepFiniteRangeMarkedCenteredDisplacementMeanZero (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (k:Fin 2) (T:NNReal):
    (∫a,asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  unfold asepFiniteRangeMarkedCenteredAxisDisplacement
  rw [integral_sub ((asepFiniteRangeMarkedAxisDisplacementL2 D hD ρ hρ hρ1 p hp k T).integrable (by norm_num)) (integrable_const _)]
  unfold asepFiniteRangeMarkedAxisDisplacement asepFiniteRangeRateMean
  rw [integral_finset_sum Finset.univ (fun i _=>(asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i T).const_mul _)]
  simp_rw [integral_const_mul,asepFiniteRangeMarkedCountInitialMoment D hD ρ hρ hρ1 p hp]
  rw [←Finset.sum_attach D]
  simp [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
#print axioms asepFiniteRangeMarkedCountInitialMoment
#print axioms asepFiniteRangeMarkedAxisDisplacementL2
#print axioms asepFiniteRangeMarkedCenteredDisplacementL2
#print axioms asepFiniteRangeMarkedCenteredDisplacementMeanZero
end
end ASEPTwoPin
