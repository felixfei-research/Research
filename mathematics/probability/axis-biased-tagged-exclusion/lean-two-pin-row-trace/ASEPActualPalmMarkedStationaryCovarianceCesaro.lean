import ASEPActualPalmMarkedStationaryCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmHilbertCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (t:ℝ):ℝ:=
  (inner ℂ f ((actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t f)).re

theorem actualPalmHilbertCovarianceContinuousOn (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2):
    ContinuousOn (actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos f) (Ici 0):=
  (Complex.reCLM.comp ((innerSL ℂ f).restrictScalars ℝ)).continuous.comp_continuousOn
    ((actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).strongContinuous f)

theorem actualPalmHilbertCovarianceBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (t:ℝ) (ht:0≤t):
    |actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos f t|≤‖f‖^2:=by
  unfold actualPalmHilbertCovariance
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left ((actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).contract t ht f) (norm_nonneg _)))

theorem actualPalmHilbertCovarianceCesaro (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (hf:f ∅=0):
    Tendsto (fun t:ℝ=>t⁻¹*(∫r in 0..t,actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos f r)) atTop (𝓝 0):=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  let E:GlobalCloudL2→L[ℝ]ℝ:=Complex.reCLM.comp ((innerSL ℂ f).restrictScalars ℝ)
  have H:∀t:ℝ,0<t→t⁻¹*(∫r in 0..t,actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos f r)=E (actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f):=by
    intro t ht
    have hI:IntervalIntegrable (fun r=>S.P r f) volume 0 t:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.le]
      exact (S.strongContinuous f).mono (fun x hx=>hx.1)
    change t⁻¹*(∫r in 0..t,E (S.P r f))=E (t⁻¹ • ∫r in 0..t,S.P r f)
    rw [E.intervalIntegral_comp_comm hI,map_smul,smul_eq_mul]
  have h:=(E.continuous.tendsto 0).comp (actualPalmHilbertCenteredMeanErgodic ρ hρ hρ1 p hp hpos f hf)
  rw [map_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (H t ht).symm

theorem actualPalmMarkedEnvRealObsCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0) (s t:NNReal):
    (∫a,actualPalmMarkedEnvRealObs F a s*actualPalmMarkedEnvRealObs F a t ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos (actualPalmSupClosureL2Map ρ hρ hρ1 F) |(t:ℝ)-(s:ℝ)|:=by
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    exact actualPalmMarkedEnvRealObsCovarianceOrdered ρ hρ hρ1 p hp hpos F F hF s t h
  · subst t
    rw [sub_self,abs_zero]
    let r:=fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedEnvRegularization a s
    let H:=fun η:ActualPalmConfig=>(F.1 η).re*(F.1 η).re
    have hM:Measurable H:=(Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)).mul (Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F))
    change (∫a,H (r a) ∂_)=_
    rw [←integral_map (actualPalmMarkedEnvRegularizationMeasurable s).aemeasurable hM.stronglyMeasurable.aestronglyMeasurable]
    rw [actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos s]
    have he:∀η,H η=‖F.1 η‖^2:=by intro η;unfold H;rw [Complex.sq_norm,Complex.normSq_apply,hF];ring
    simp_rw [he]
    rw [actualPalmSupBernoulliNormSquareIntegral]
    unfold actualPalmHilbertCovariance
    rw [(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).identity]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) (actualPalmSupClosureL2Map ρ hρ hρ1 F)).symm
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    simp_rw [mul_comm (actualPalmMarkedEnvRealObs F _ s)]
    exact actualPalmMarkedEnvRealObsCovarianceOrdered ρ hρ hρ1 p hp hpos F F hF t s h

#print axioms actualPalmHilbertCovarianceContinuousOn
#print axioms actualPalmHilbertCovarianceBound
#print axioms actualPalmHilbertCovarianceCesaro
#print axioms actualPalmMarkedEnvRealObsCovariance
end
end ASEPTwoPin
