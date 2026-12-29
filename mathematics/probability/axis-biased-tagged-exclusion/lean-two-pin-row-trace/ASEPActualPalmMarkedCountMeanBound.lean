import ASEPActualPalmMarkedCountRateIntegrability
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountTruncMeanBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (m:ℕ) (d:NNReal):
    (∫a,((min (actualPalmMarkedCountRegularization a d i) m:ℕ):ℝ) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)≤(d:ℝ)*p i:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let τ:Fin 1→NNReal:=fun _=>0
  have hτ:StrictMono τ:=fun a b hab=>False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) hab)
  have H:=actualPalmMarkedHistoryTruncCompensation ρ hρ hρ1 p hp hpos 0 τ hτ d Set.univ MeasurableSet.univ i m
  dsimp only [τ] at H
  simp only [Set.preimage_univ,Measure.restrict_univ,zero_add] at H
  change (∫a,(∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a v.toNNReal)).re) ∂μ)=
    (∫a,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a d)).re ∂μ)-
    (∫a,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a 0)).re ∂μ) at H
  have h0:(∫a,((actualPalmMarkedCountTruncSup i m).1 (actualPalmMarkedJointRegularization a 0)).re ∂μ)=0:=by
    apply integral_eq_zero_of_ae
    filter_upwards [actualPalmMarkedCountInitialZeroAE ρ hρ hρ1 p hp] with a ha
    rw [actualPalmMarkedCountTruncSupApply]
    change ((min (actualPalmMarkedCountRegularization a 0 i) m:ℕ):ℝ)=0
    rw [ha];simp
  rw [h0,sub_zero] at H
  simp_rw [actualPalmMarkedCountTruncSupApply] at H
  change (∫a,(∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a v.toNNReal)).re) ∂μ)=∫a,((min (actualPalmMarkedCountRegularization a d i) m:ℕ):ℝ) ∂μ at H
  change (∫a,((min (actualPalmMarkedCountRegularization a d i) m:ℕ):ℝ) ∂μ)≤_
  rw [←H]
  calc
    _≤∫a:ActualPalmMarkedRealTimePath,(d:ℝ)*p i ∂μ:=integral_mono_of_nonneg
      (Eventually.of_forall fun a=>intervalIntegral.integral_nonneg_of_forall d.2 (fun v=>actualPalmMarkedCountRateSupNonneg p hp i m _))
      (integrable_const _) (Eventually.of_forall fun a=>by simpa using actualPalmMarkedCountRateIntegralBound p hp i m a 0 d)
    _=_:=by simp

theorem actualPalmMarkedCountIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (d:NNReal):
    Integrable (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a d i:ℝ))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let f:=fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a d i:ℝ)
  let g:=fun m:ℕ=>fun a:ActualPalmMarkedRealTimePath=>((min (actualPalmMarkedCountRegularization a d i) m:ℕ):ℝ)
  have hm:Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedCountRegularization a d i):=(measurable_pi_apply i).comp (actualPalmMarkedCountRegularizationMeasurable d)
  have hcast:Measurable (fun n:ℕ=>(n:ℝ)):=measurable_of_countable _
  have hf:Measurable f:=hcast.comp hm
  have hg:∀m,Measurable (g m):=fun m=>hcast.comp (hm.min (measurable_const (a:=m)))
  have hi:∀m,Integrable (g m) μ:=fun m=>Integrable.of_bound (hg m).stronglyMeasurable.aestronglyMeasurable m
    (Eventually.of_forall fun a=>by unfold g;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact_mod_cast min_le_right _ _)
  have hmono:Monotone (fun m=>fun a=>ENNReal.ofReal (g m a)):=by
    intro m k h a
    apply ENNReal.ofReal_le_ofReal
    unfold g;exact_mod_cast min_le_min_left _ h
  have hsup:∀a,ENNReal.ofReal (f a)=⨆m,ENNReal.ofReal (g m a):=by
    intro a
    apply le_antisymm
    · apply le_iSup_of_le (actualPalmMarkedCountRegularization a d i)
      simp [f,g]
    · apply iSup_le
      intro m;apply ENNReal.ofReal_le_ofReal;unfold f g;exact_mod_cast min_le_left _ _
  refine ⟨hf.stronglyMeasurable.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he:(∫⁻a,ENNReal.ofReal ‖f a‖ ∂μ)=∫⁻a,⨆m,ENNReal.ofReal (g m a) ∂μ:=by
    apply lintegral_congr
    intro a;rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity),hsup]
  rw [he,lintegral_iSup (μ:=μ) (f:=fun m a=>ENNReal.ofReal (g m a)) (fun m=>ENNReal.measurable_ofReal.comp (hg m)) hmono]
  apply lt_of_le_of_lt (iSup_le fun m=>?_) (ENNReal.ofReal_lt_top (r:=(d:ℝ)*p i))
  rw [←ofReal_integral_eq_lintegral_ofReal (hi m) (Eventually.of_forall fun a=>by unfold g;positivity)]
  exact ENNReal.ofReal_le_ofReal (actualPalmMarkedCountTruncMeanBound ρ hρ hρ1 p hp hpos i m d)

#print axioms actualPalmMarkedCountTruncMeanBound
#print axioms actualPalmMarkedCountIntegrable
end
end ASEPTwoPin
