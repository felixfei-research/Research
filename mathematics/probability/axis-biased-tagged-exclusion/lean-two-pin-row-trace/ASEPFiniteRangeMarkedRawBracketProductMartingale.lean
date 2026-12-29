import ASEPFiniteRangeMarkedLocalizedRawCovarianceExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedRawProductMinusBracket (D:Finset Site) (p:Site→ℝ) (i j:{z:Site // z∈D}) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a-asepFiniteRangeMarkedRawCountBracket D p i j t a

theorem asepFiniteRangeMarkedRawCountBracketIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i)  (i j:{z:Site // z∈D}) (t:NNReal):
    Integrable (asepFiniteRangeMarkedRawCountBracket D p i j t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  by_cases h:i=j
  · subst j
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
    apply (asepFiniteRangeMarkedIntegratedRateIntegrable D μ p hp i 0 t).congr
    filter_upwards [asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i t] with a ha
    simp [asepFiniteRangeMarkedRawCountBracket,ha]
  · have he:asepFiniteRangeMarkedRawCountBracket D p i j t=(fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(0:ℝ)):=funext fun a=>if_neg h
    rw [he]
    exact integrable_zero _ _ _

theorem asepFiniteRangeMarkedRawBracketProductMartingale (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i)  (i j:{z:Site // z∈D}):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedRawProductMinusBracket D p i j t))∧
    (∀t,Integrable (asepFiniteRangeMarkedRawProductMinusBracket D p i j t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
      (∫a in B,asepFiniteRangeMarkedRawProductMinusBracket D p i j t a ∂μ)=∫a in B,asepFiniteRangeMarkedRawProductMinusBracket D p i j s a ∂μ:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have hI (t:NNReal):Integrable (fun a=>asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a) μ:=
    (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i t).integrable_mul (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j t)
  refine ⟨fun t=>((asepFiniteRangeMarkedCompensatedCountAdapted D p i t).mul (asepFiniteRangeMarkedCompensatedCountAdapted D p j t)).sub
    (asepFiniteRangeMarkedRawCountBracketAdapted D p i j t),fun t=>(hI t).sub (asepFiniteRangeMarkedRawCountBracketIntegrable D ρ hρ hρ1 p hp i j t),?_⟩
  intro s t hst B hB
  let N:=fun (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D))=>if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0
  let A:=asepFiniteRangeMarkedRawCountBracket D p i j
  let F:=fun t a=>asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a
  have hN (u:NNReal):Integrable (N u) μ:=by
    unfold N
    split_ifs
    · exact asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i u
    · exact integrable_zero _ _ _
  have hA (u:NNReal):Integrable (A u) μ:=asepFiniteRangeMarkedRawCountBracketIntegrable D ρ hρ hρ1 p hp i j u
  have h1:=asepFiniteRangeMarkedLocalizedRawMartingaleCovarianceExact D ρ hρ hρ1 p hp i j s t hst B hB
  have he:(fun a=>if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) else 0)=(fun a=>N t a-N s a):=by
    funext a;unfold N;split_ifs <;> simp
  rw [he,integral_sub (hN t).integrableOn (hN s).integrableOn] at h1
  have h2: (∫a in B,N t a-A t a ∂μ)=∫a in B,N s a-A s a ∂μ:=
    (asepFiniteRangeMarkedRawCountBracketCompensation D ρ hρ hρ1 p hp i j).2.2 s t hst B hB
  rw [integral_sub (hN t).integrableOn (hA t).integrableOn,integral_sub (hN s).integrableOn (hA s).integrableOn] at h2
  change (∫a in B,F t a-A t a ∂μ)=∫a in B,F s a-A s a ∂μ
  rw [integral_sub (hI t).integrableOn (hA t).integrableOn,integral_sub (hI s).integrableOn (hA s).integrableOn]
  linarith only [h1,h2]

#print axioms asepFiniteRangeMarkedRawCountBracketIntegrable
#print axioms asepFiniteRangeMarkedRawBracketProductMartingale
end
end ASEPTwoPin
