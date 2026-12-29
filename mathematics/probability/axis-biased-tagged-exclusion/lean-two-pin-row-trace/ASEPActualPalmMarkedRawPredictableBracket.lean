import ASEPActualPalmMarkedCountSquareMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCompensatedCountSquareIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal):
    Integrable (fun a=>actualPalmMarkedCompensatedCount p i t a ^2) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have H:Integrable (fun a:ActualPalmMarkedRealTimePath=>2*(actualPalmMarkedCountRegularization a t i:ℝ)^2+2*((t:ℝ)*p i)^2) μ:=
    ((actualPalmMarkedCountSquareIntegrable ρ hρ hρ1 p hp hpos i t).const_mul 2).add (integrable_const _)
  apply H.mono'
  · exact (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i t).aestronglyMeasurable.pow 2
  · filter_upwards [actualPalmMarkedAdaptedCumulativeRateExactAE ρ hρ hρ1 p hp hpos i t] with a ha
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold actualPalmMarkedCompensatedCount
    rw [ha]
    have H:=actualPalmMarkedIntegratedRateBounds p hp i 0 t a
    have hP:0≤(t:ℝ)*p i:=mul_nonneg t.2 (hp i)
    nlinarith [sq_nonneg ((actualPalmMarkedCountRegularization a t i:ℝ)+actualPalmMarkedIntegratedRate p i 0 t a),
      mul_nonneg (sub_nonneg.mpr H.2) (add_nonneg hP H.1)]

theorem actualPalmMarkedCompensatedCountL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal):
    MemLp (actualPalmMarkedCompensatedCount p i t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (memLp_two_iff_integrable_sq (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i t).aestronglyMeasurable).mpr
    (actualPalmMarkedCompensatedCountSquareIntegrable ρ hρ hρ1 p hp hpos i t)

theorem actualPalmMarkedCumulativeRateIncrementBounds (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (a:ActualPalmMarkedRealTimePath)
    (s t:NNReal) (hst:s≤t):
    0≤actualPalmMarkedIntegratedRate p i 0 t a-actualPalmMarkedIntegratedRate p i 0 s a∧
    actualPalmMarkedIntegratedRate p i 0 t a-actualPalmMarkedIntegratedRate p i 0 s a≤((t:ℝ)-(s:ℝ))*p i:=by
  let d:=t-s
  have he:s+d=t:=add_tsub_cancel_of_le hst
  have H:=actualPalmMarkedIntegratedRateAdd p hp i s d a
  rw [he] at H
  have HB:=actualPalmMarkedIntegratedRateBounds p hp i s d a
  have hD:(d:ℝ)=(t:ℝ)-(s:ℝ):=NNReal.coe_sub hst
  rw [hD] at HB
  constructor <;> linarith [HB.1,HB.2]

theorem actualPalmMarkedCumulativeRateLipschitz (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (a:ActualPalmMarkedRealTimePath):
    LipschitzWith ⟨p i,hp i⟩ (fun t:NNReal=>actualPalmMarkedIntegratedRate p i 0 t a):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,NNReal.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_sub_comm (actualPalmMarkedIntegratedRate p i 0 s a),abs_of_nonneg (actualPalmMarkedCumulativeRateIncrementBounds p hp i a s t h).1,
      abs_sub_comm (s:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact (actualPalmMarkedCumulativeRateIncrementBounds p hp i a s t h).2.trans_eq (mul_comm _ _)
  · rw [abs_of_nonneg (actualPalmMarkedCumulativeRateIncrementBounds p hp i a t s h).1,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact (actualPalmMarkedCumulativeRateIncrementBounds p hp i a t s h).2.trans_eq (mul_comm _ _)

def actualPalmMarkedRawCountBracket (p:Fin 4→ℝ) (i j:Fin 4) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  if i=j then actualPalmMarkedAdaptedCumulativeRate p i t a else 0

theorem actualPalmMarkedRawCountBracketAdapted (p:Fin 4→ℝ) (i j:Fin 4) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedRawCountBracket p i j t):=by
  by_cases h:i=j
  · have he:actualPalmMarkedRawCountBracket p i j t=actualPalmMarkedAdaptedCumulativeRate p i t:=funext fun a=>if_pos h
    rw [he];exact actualPalmMarkedAdaptedCumulativeRateMeasurable p i t
  · letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
    have he:actualPalmMarkedRawCountBracket p i j t=(fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)):=funext fun a=>if_neg h
    rw [he];exact stronglyMeasurable_const

theorem actualPalmMarkedRawCountBracketContinuousAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,Continuous (fun t=>actualPalmMarkedRawCountBracket p i j t a)∧
      Monotone (fun t=>actualPalmMarkedRawCountBracket p i j t a):=by
  filter_upwards [actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i] with a ha
  by_cases h:i=j
  · have he:(fun t=>actualPalmMarkedRawCountBracket p i j t a)=fun t=>actualPalmMarkedIntegratedRate p i 0 t a:=by funext t;unfold actualPalmMarkedRawCountBracket;rw [if_pos h,ha t]
    rw [he]
    exact ⟨(actualPalmMarkedCumulativeRateLipschitz p hp i a).continuous,fun s t hst=>sub_nonneg.mp (actualPalmMarkedCumulativeRateIncrementBounds p hp i a s t hst).1⟩
  · simp [actualPalmMarkedRawCountBracket,h,continuous_const,monotone_const]

theorem actualPalmMarkedRawCountBracketCompensation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4):
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (fun a=>
      (if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0)-actualPalmMarkedRawCountBracket p i j t a))∧
    (∀t,Integrable (fun a=>(if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0)-actualPalmMarkedRawCountBracket p i j t a)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))∧
    ∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,
      @MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,(if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0)-actualPalmMarkedRawCountBracket p i j t a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ∫a in B,(if i=j then (actualPalmMarkedCountRegularization a s i:ℝ) else 0)-actualPalmMarkedRawCountBracket p i j s a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp:=by
  by_cases h:i=j
  · simpa [actualPalmMarkedRawCountBracket,actualPalmMarkedCompensatedCount,h] using actualPalmMarkedCompensatedCountMartingale ρ hρ hρ1 p hp hpos i
  · refine ⟨?_,?_,?_⟩
    · intro t
      letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
      simpa [actualPalmMarkedRawCountBracket,h] using (stronglyMeasurable_const:StronglyMeasurable (fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)))
    · intro t
      simp [actualPalmMarkedRawCountBracket,h]
    · simp [actualPalmMarkedRawCountBracket,h]

#print axioms actualPalmMarkedCompensatedCountSquareIntegrable
#print axioms actualPalmMarkedCompensatedCountL2
#print axioms actualPalmMarkedCumulativeRateIncrementBounds
#print axioms actualPalmMarkedCumulativeRateLipschitz
#print axioms actualPalmMarkedRawCountBracketAdapted
#print axioms actualPalmMarkedRawCountBracketContinuousAE
#print axioms actualPalmMarkedRawCountBracketCompensation
end
end ASEPTwoPin
