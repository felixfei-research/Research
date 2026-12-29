import ASEPFiniteRangeMarkedCountSquareMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCompensatedCountSquareIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal):
    Integrable (fun a=>asepFiniteRangeMarkedCompensatedCount D p i t a ^2) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H:Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>2*(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)^2+2*((t:ℝ)*p i)^2) μ:=
    ((asepFiniteRangeMarkedCountSquareIntegrable D ρ hρ hρ1 p hp i t).const_mul 2).add (integrable_const _)
  apply H.mono'
  · exact (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i t).aestronglyMeasurable.pow 2
  · filter_upwards [asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i t] with a ha
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold asepFiniteRangeMarkedCompensatedCount
    rw [ha]
    have H:=asepFiniteRangeMarkedIntegratedRateBounds D p hp i 0 t a
    have hP:0≤(t:ℝ)*p i:=mul_nonneg t.2 (hp i)
    nlinarith [sq_nonneg ((asepFiniteRangeMarkedCountRegularization D a t i:ℝ)+asepFiniteRangeMarkedIntegratedRate D p i 0 t a),
      mul_nonneg (sub_nonneg.mpr H.2) (add_nonneg hP H.1)]

theorem asepFiniteRangeMarkedCompensatedCountL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (t:NNReal):
    MemLp (asepFiniteRangeMarkedCompensatedCount D p i t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (memLp_two_iff_integrable_sq (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i t).aestronglyMeasurable).mpr
    (asepFiniteRangeMarkedCompensatedCountSquareIntegrable D ρ hρ hρ1 p hp i t)

theorem asepFiniteRangeMarkedCumulativeRateIncrementBounds (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (a:(ASEPFiniteRangeMarkedRealTimePath D))
    (s t:NNReal) (hst:s≤t):
    0≤asepFiniteRangeMarkedIntegratedRate D p i 0 t a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a∧
    asepFiniteRangeMarkedIntegratedRate D p i 0 t a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a≤((t:ℝ)-(s:ℝ))*p i:=by
  let d:=t-s
  have he:s+d=t:=add_tsub_cancel_of_le hst
  have H:=asepFiniteRangeMarkedIntegratedRateAdd D p hp i s d a
  rw [he] at H
  have HB:=asepFiniteRangeMarkedIntegratedRateBounds D p hp i s d a
  have hD:(d:ℝ)=(t:ℝ)-(s:ℝ):=NNReal.coe_sub hst
  rw [hD] at HB
  constructor <;> linarith [HB.1,HB.2]

theorem asepFiniteRangeMarkedCumulativeRateLipschitz (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    LipschitzWith ⟨p i,hp i⟩ (fun t:NNReal=>asepFiniteRangeMarkedIntegratedRate D p i 0 t a):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,NNReal.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_sub_comm (asepFiniteRangeMarkedIntegratedRate D p i 0 s a),abs_of_nonneg (asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a s t h).1,
      abs_sub_comm (s:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact (asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a s t h).2.trans_eq (mul_comm _ _)
  · rw [abs_of_nonneg (asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a t s h).1,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact (asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a t s h).2.trans_eq (mul_comm _ _)

def asepFiniteRangeMarkedRawCountBracket (D:Finset Site) (p:Site→ℝ) (i j:{z:Site // z∈D}) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  if i=j then asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a else 0

theorem asepFiniteRangeMarkedRawCountBracketAdapted (D:Finset Site) (p:Site→ℝ) (i j:{z:Site // z∈D}) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedRawCountBracket D p i j t):=by
  by_cases h:i=j
  · have he:asepFiniteRangeMarkedRawCountBracket D p i j t=asepFiniteRangeMarkedAdaptedCumulativeRate D p i t:=funext fun a=>if_pos h
    rw [he];exact asepFiniteRangeMarkedAdaptedCumulativeRateMeasurable D p i t
  · letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
    have he:asepFiniteRangeMarkedRawCountBracket D p i j t=(fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(0:ℝ)):=funext fun a=>if_neg h
    rw [he];exact stronglyMeasurable_const

theorem asepFiniteRangeMarkedRawCountBracketContinuousAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i j:{z:Site // z∈D}):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,Continuous (fun t=>asepFiniteRangeMarkedRawCountBracket D p i j t a)∧
      Monotone (fun t=>asepFiniteRangeMarkedRawCountBracket D p i j t a):=by
  filter_upwards [asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i] with a ha
  by_cases h:i=j
  · have he:(fun t=>asepFiniteRangeMarkedRawCountBracket D p i j t a)=fun t=>asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by funext t;unfold asepFiniteRangeMarkedRawCountBracket;rw [if_pos h,ha t]
    rw [he]
    exact ⟨(asepFiniteRangeMarkedCumulativeRateLipschitz D p hp i a).continuous,fun s t hst=>sub_nonneg.mp (asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a s t hst).1⟩
  · simp [asepFiniteRangeMarkedRawCountBracket,h,continuous_const,monotone_const]

theorem asepFiniteRangeMarkedRawCountBracketCompensation (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i j:{z:Site // z∈D}):
    (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (fun a=>
      (if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0)-asepFiniteRangeMarkedRawCountBracket D p i j t a))∧
    (∀t,Integrable (fun a=>(if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0)-asepFiniteRangeMarkedRawCountBracket D p i j t a)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),
      @MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
      (∫a in B,(if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0)-asepFiniteRangeMarkedRawCountBracket D p i j t a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫a in B,(if i=j then (asepFiniteRangeMarkedCountRegularization D a s i:ℝ) else 0)-asepFiniteRangeMarkedRawCountBracket D p i j s a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=by
  by_cases h:i=j
  · simpa [asepFiniteRangeMarkedRawCountBracket,asepFiniteRangeMarkedCompensatedCount,h] using asepFiniteRangeMarkedCompensatedCountMartingale D ρ hρ hρ1 p hp i
  · refine ⟨?_,?_,?_⟩
    · intro t
      letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
      simpa [asepFiniteRangeMarkedRawCountBracket,h] using (stronglyMeasurable_const:StronglyMeasurable (fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(0:ℝ)))
    · intro t
      simp [asepFiniteRangeMarkedRawCountBracket,h]
    · simp [asepFiniteRangeMarkedRawCountBracket,h]

#print axioms asepFiniteRangeMarkedCompensatedCountSquareIntegrable
#print axioms asepFiniteRangeMarkedCompensatedCountL2
#print axioms asepFiniteRangeMarkedCumulativeRateIncrementBounds
#print axioms asepFiniteRangeMarkedCumulativeRateLipschitz
#print axioms asepFiniteRangeMarkedRawCountBracketAdapted
#print axioms asepFiniteRangeMarkedRawCountBracketContinuousAE
#print axioms asepFiniteRangeMarkedRawCountBracketCompensation
end
end ASEPTwoPin
