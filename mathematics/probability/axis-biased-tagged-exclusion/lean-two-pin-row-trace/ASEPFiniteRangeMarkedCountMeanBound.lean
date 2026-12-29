import ASEPFiniteRangeMarkedCountRateIntegrability
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountTruncMeanBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (m:ℕ) (d:NNReal):
    (∫a,((min (asepFiniteRangeMarkedCountRegularization D a d i) m:ℕ):ℝ) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤(d:ℝ)*p i:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let τ:Fin 1→NNReal:=fun _=>0
  have hτ:StrictMono τ:=fun a b hab=>False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) hab)
  have H:=asepFiniteRangeMarkedHistoryTruncCompensation D ρ hρ hρ1 p hp 0 τ hτ d Set.univ MeasurableSet.univ i m
  dsimp only [τ] at H
  simp only [Set.preimage_univ,Measure.restrict_univ,zero_add] at H
  change (∫a,(∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) ∂μ)=
    (∫a,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a d)).re ∂μ)-
    (∫a,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a 0)).re ∂μ) at H
  have h0:(∫a,((asepFiniteRangeMarkedCountTruncSup D i m).1 (asepFiniteRangeMarkedJointRegularization D a 0)).re ∂μ)=0:=by
    apply integral_eq_zero_of_ae
    filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p hp] with a ha
    rw [asepFiniteRangeMarkedCountTruncSupApply D]
    change ((min (asepFiniteRangeMarkedCountRegularization D a 0 i) m:ℕ):ℝ)=0
    rw [ha];simp
  rw [h0,sub_zero] at H
  simp_rw [asepFiniteRangeMarkedCountTruncSupApply D] at H
  change (∫a,(∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) ∂μ)=∫a,((min (asepFiniteRangeMarkedCountRegularization D a d i) m:ℕ):ℝ) ∂μ at H
  change (∫a,((min (asepFiniteRangeMarkedCountRegularization D a d i) m:ℕ):ℝ) ∂μ)≤_
  rw [←H]
  calc
    _≤∫a:(ASEPFiniteRangeMarkedRealTimePath D),(d:ℝ)*p i ∂μ:=integral_mono_of_nonneg
      (Eventually.of_forall fun a=>intervalIntegral.integral_nonneg_of_forall d.2 (fun v=>asepFiniteRangeMarkedCountRateSupNonneg D p hp i m _))
      (integrable_const _) (Eventually.of_forall fun a=>by simpa using asepFiniteRangeMarkedCountRateIntegralBound D p hp i m a 0 d)
    _=_:=by simp

theorem asepFiniteRangeMarkedCountIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (d:NNReal):
    Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a d i:ℝ))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a d i:ℝ)
  let g:=fun m:ℕ=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>((min (asepFiniteRangeMarkedCountRegularization D a d i) m:ℕ):ℝ)
  have hm:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedCountRegularization D a d i):=(measurable_pi_apply i).comp (asepFiniteRangeMarkedCountRegularizationMeasurable D d)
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
    · apply le_iSup_of_le (asepFiniteRangeMarkedCountRegularization D a d i)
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
  exact ENNReal.ofReal_le_ofReal (asepFiniteRangeMarkedCountTruncMeanBound D ρ hρ hρ1 p hp i m d)

#print axioms asepFiniteRangeMarkedCountTruncMeanBound
#print axioms asepFiniteRangeMarkedCountIntegrable
end
end ASEPTwoPin
