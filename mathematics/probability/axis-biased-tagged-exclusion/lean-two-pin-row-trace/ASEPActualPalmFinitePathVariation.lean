import ASEPActualPalmRealTimeFlipBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualBoolFlip (a b:Bool):ℝ≥0∞:=if a=b then 0 else 1

theorem actualBoolFlipTriangle (a b c:Bool):actualBoolFlip a c≤actualBoolFlip a b+actualBoolFlip b c:=by
  cases a <;> cases b <;> cases c <;> simp [actualBoolFlip]

def actualBoolFiniteVariation : (n:ℕ)→(Fin (n+1)→Bool)→ℝ≥0∞
  | 0, _=>0
  | n+1, a=>actualBoolFiniteVariation n (Fin.init a)+actualBoolFlip (a ((Fin.last n).castSucc)) (a (Fin.last (n+1)))

theorem actualBoolFiniteVariationMeasurable (n:ℕ) (f:Fin (n+1)→ActualPalmRealTimePath→Bool)
    (hf:∀i,Measurable (f i)):Measurable (fun a=>actualBoolFiniteVariation n (fun i=>f i a)):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    change Measurable (fun a=>actualBoolFiniteVariation n (fun i=>f i.castSucc a)+actualBoolFlip (f (Fin.last n).castSucc a) (f (Fin.last (n+1)) a))
    apply (ih (fun i=>f i.castSucc) (fun i=>hf i.castSucc)).add
    unfold actualBoolFlip
    apply Measurable.ite
    · simpa only [Set.compl_setOf,not_ne_iff] using (actualMeasurableBoolNe _ _ (hf (Fin.last n).castSucc) (hf (Fin.last (n+1)))).compl
    · exact measurable_const
    · exact measurable_const

theorem actualPalmRealTimeFlipBoundAll (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site):
    ∃C:ℝ,0≤C∧∀s t:ℝ,s≤t→
      actualPalmRealTimeMeasure ρ hρ hρ1 p hp (actualPalmRealTimeFlipEvent s t x)≤ENNReal.ofReal (C*(t-s)):=by
  obtain ⟨C,hC,H⟩:=actualPalmRealTimeFlipBound ρ hρ hρ1 p hp hpos x
  refine ⟨max C 1,hC.trans (le_max_left _ _),?_⟩
  intro s t hst
  by_cases h:t-s≤1
  · exact (H s t hst h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst)))
  · haveI:=actualPalmRealTimeProbability ρ hρ hρ1 p hp
    calc
      _≤1:=by rw [←@measure_univ _ _ (actualPalmRealTimeMeasure ρ hρ hρ1 p hp) _];exact measure_mono (Set.subset_univ _)
      _≤ENNReal.ofReal (max C 1*(t-s)):=by
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        calc
          1≤t-s:=le_of_not_ge h
          _=1*(t-s):=by ring
          _≤max C 1*(t-s):=mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hst)

theorem actualPalmRealTimeFlipIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:ℝ) (x:Site):
    (∫⁻a,actualBoolFlip (a (s,x)) (a (t,x)) ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=
      actualPalmRealTimeMeasure ρ hρ hρ1 p hp (actualPalmRealTimeFlipEvent s t x):=by
  have he:(fun a:ActualPalmRealTimePath=>actualBoolFlip (a (s,x)) (a (t,x)))=
      (actualPalmRealTimeFlipEvent s t x).indicator (fun _=>1):=by
    funext a
    unfold actualBoolFlip actualPalmRealTimeFlipEvent
    by_cases h:a (s,x)=a (t,x) <;> simp [h]
  rw [he,lintegral_indicator (actualPalmRealTimeFlipMeasurable s t x),lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,one_mul]

#print axioms actualBoolFlipTriangle
#print axioms actualBoolFiniteVariationMeasurable
#print axioms actualPalmRealTimeFlipBoundAll
#print axioms actualPalmRealTimeFlipIntegral
end
end ASEPTwoPin
