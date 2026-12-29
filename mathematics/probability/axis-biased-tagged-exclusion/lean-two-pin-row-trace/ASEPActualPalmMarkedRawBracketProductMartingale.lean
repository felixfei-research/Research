import ASEPActualPalmMarkedLocalizedRawCovarianceExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedRawProductMinusBracket (p:Fin 4→ℝ) (i j:Fin 4) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedCompensatedCount p j t a-actualPalmMarkedRawCountBracket p i j t a

theorem actualPalmMarkedRawCountBracketIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (t:NNReal):
    Integrable (actualPalmMarkedRawCountBracket p i j t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  by_cases h:i=j
  · subst j
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
    apply (actualPalmMarkedIntegratedRateIntegrable μ p hp i 0 t).congr
    filter_upwards [actualPalmMarkedAdaptedCumulativeRateExactAE ρ hρ hρ1 p hp hpos i t] with a ha
    simp [actualPalmMarkedRawCountBracket,ha]
  · have he:actualPalmMarkedRawCountBracket p i j t=(fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)):=funext fun a=>if_neg h
    rw [he]
    exact integrable_zero _ _ _

theorem actualPalmMarkedRawBracketProductMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i j:Fin 4):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedRawProductMinusBracket p i j t))∧
    (∀t,Integrable (actualPalmMarkedRawProductMinusBracket p i j t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,actualPalmMarkedRawProductMinusBracket p i j t a ∂μ)=∫a in B,actualPalmMarkedRawProductMinusBracket p i j s a ∂μ:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have hI (t:NNReal):Integrable (fun a=>actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedCompensatedCount p j t a) μ:=
    (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i t).integrable_mul (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j t)
  refine ⟨fun t=>((actualPalmMarkedCompensatedCountAdapted p i t).mul (actualPalmMarkedCompensatedCountAdapted p j t)).sub
    (actualPalmMarkedRawCountBracketAdapted p i j t),fun t=>(hI t).sub (actualPalmMarkedRawCountBracketIntegrable ρ hρ hρ1 p hp hpos i j t),?_⟩
  intro s t hst B hB
  let N:=fun (t:NNReal) (a:ActualPalmMarkedRealTimePath)=>if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0
  let A:=actualPalmMarkedRawCountBracket p i j
  let F:=fun t a=>actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedCompensatedCount p j t a
  have hN (u:NNReal):Integrable (N u) μ:=by
    unfold N
    split_ifs
    · exact actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i u
    · exact integrable_zero _ _ _
  have hA (u:NNReal):Integrable (A u) μ:=actualPalmMarkedRawCountBracketIntegrable ρ hρ hρ1 p hp hpos i j u
  have h1:=actualPalmMarkedLocalizedRawMartingaleCovarianceExact ρ hρ hρ1 p hp hpos i j s t hst B hB
  have he:(fun a=>if i=j then (actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0)=(fun a=>N t a-N s a):=by
    funext a;unfold N;split_ifs <;> simp
  rw [he,integral_sub (hN t).integrableOn (hN s).integrableOn] at h1
  have h2: (∫a in B,N t a-A t a ∂μ)=∫a in B,N s a-A s a ∂μ:=
    (actualPalmMarkedRawCountBracketCompensation ρ hρ hρ1 p hp hpos i j).2.2 s t hst B hB
  rw [integral_sub (hN t).integrableOn (hA t).integrableOn,integral_sub (hN s).integrableOn (hA s).integrableOn] at h2
  change (∫a in B,F t a-A t a ∂μ)=∫a in B,F s a-A s a ∂μ
  rw [integral_sub (hI t).integrableOn (hA t).integrableOn,integral_sub (hI s).integrableOn (hA s).integrableOn]
  linarith only [h1,h2]

#print axioms actualPalmMarkedRawCountBracketIntegrable
#print axioms actualPalmMarkedRawBracketProductMartingale
end
end ASEPTwoPin
