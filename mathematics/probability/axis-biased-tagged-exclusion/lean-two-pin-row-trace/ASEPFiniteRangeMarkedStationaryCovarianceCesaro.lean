import ASEPFiniteRangeMarkedStationaryCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeHilbertCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (t:ℝ):ℝ:=
  (inner ℂ f (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t f)).re

theorem asepFiniteRangeHilbertCovarianceContinuousOn (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2):
    ContinuousOn (asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f) (Ici 0):=
  (Complex.reCLM.comp ((innerSL ℂ f).restrictScalars ℝ)).continuous.comp_continuousOn
    (asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos f)

theorem asepFiniteRangeHilbertCovarianceBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (t:ℝ) (ht:0≤t):
    |asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f t|≤‖f‖^2:=by
  unfold asepFiniteRangeHilbertCovariance
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp t ht f) (norm_nonneg _)))

theorem asepFiniteRangeHilbertCovarianceCesaro (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (hf:f ∅=0):
    Tendsto (fun t:ℝ=>t⁻¹*(∫r in 0..t,asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f r)) atTop (𝓝 0):=by
  let S:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  let E:GlobalCloudL2→L[ℝ]ℝ:=Complex.reCLM.comp ((innerSL ℂ f).restrictScalars ℝ)
  have H:∀t:ℝ,0<t→t⁻¹*(∫r in 0..t,asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f r)=E (asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t f):=by
    intro t ht
    have hI:IntervalIntegrable (fun r=>S r f) volume 0 t:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.le]
      exact (asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos f).mono (fun x hx=>hx.1)
    change t⁻¹*(∫r in 0..t,E (S r f))=E (t⁻¹ • ∫r in 0..t,S r f)
    rw [E.intervalIntegral_comp_comm hI,map_smul,smul_eq_mul]
  have h:=(E.continuous.tendsto 0).comp (asepFiniteRangeHilbertCenteredMeanErgodic ρ hρ hρ1 D hD p hp hpos f hf)
  rw [map_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (H t ht).symm

theorem asepFiniteRangeMarkedEnvRealObsCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0) (s t:NNReal):
    (∫a,asepFiniteRangeMarkedEnvRealObs D F a s*asepFiniteRangeMarkedEnvRealObs D F a t ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos (actualPalmSupClosureL2Map ρ hρ hρ1 F) |(t:ℝ)-(s:ℝ)|:=by
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    exact asepFiniteRangeMarkedEnvRealObsCovarianceOrdered ρ hρ hρ1 D hD p hp F F hF s t h
  · subst t
    rw [sub_self,abs_zero]
    let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedEnvRegularization D a s
    let H:=fun η:ActualPalmConfig=>(F.1 η).re*(F.1 η).re
    have hM:Measurable H:=(Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)).mul (Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F))
    change (∫a,H (r a) ∂_)=_
    rw [←integral_map (asepFiniteRangeMarkedEnvRegularizationMeasurable D s).aemeasurable hM.stronglyMeasurable.aestronglyMeasurable]
    rw [asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp s]
    have he:∀η,H η=‖F.1 η‖^2:=by intro η;unfold H;rw [Complex.sq_norm,Complex.normSq_apply,hF];ring
    simp_rw [he]
    rw [actualPalmSupBernoulliNormSquareIntegral]
    unfold asepFiniteRangeHilbertCovariance
    rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,asepFiniteRangeHilbertSemigroupZero]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) (actualPalmSupClosureL2Map ρ hρ hρ1 F)).symm
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    simp_rw [mul_comm (asepFiniteRangeMarkedEnvRealObs D F _ s)]
    exact asepFiniteRangeMarkedEnvRealObsCovarianceOrdered ρ hρ hρ1 D hD p hp F F hF t s h

#print axioms asepFiniteRangeHilbertCovarianceContinuousOn
#print axioms asepFiniteRangeHilbertCovarianceBound
#print axioms asepFiniteRangeHilbertCovarianceCesaro
#print axioms asepFiniteRangeMarkedEnvRealObsCovariance
end
end ASEPTwoPin
