import ASEPFiniteRangeMarkedWeightedCorrectedCylinderDensity
import ASEPActualPalmMarkedCorrectedCylinderBracketIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderBracketIntegralAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a=
        ∫v in 0..(t:ℝ),asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have hRaw:∀ᵐa∂μ,∀i:{z:Site // z∈D},∀t:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
    rw [ae_all_iff];exact fun i=>asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i
  have hMix:∀ᵐa∂μ,∀i:{z:Site // z∈D},∀t:NNReal,asepFiniteRangeMarkedMixedBracket D ρ p i V g t a=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) 0 t a:=by
    rw [ae_all_iff];exact fun i=>asepFiniteRangeMarkedMixedBracketExactAE D ρ hρ hρ1 p hp hpos i V g
  filter_upwards [hRaw,hMix,asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos V g] with a hRaw hMix hEnv
  intro t
  let w:=asepFiniteRangeMarkedWeightedJumpWeight D k
  let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  let C:=asepFiniteRangeMarkedCylinderBracketObs D ρ p V g
  let M:=fun i=>asepFiniteRangeMarkedMixedBracketObs D ρ p i V g
  let z:=fun (v:ℝ)=>asepFiniteRangeMarkedJointRegularization D a v.toNNReal
  let f:=fun (i:{z:Site // z∈D}) (v:ℝ)=>w i^2*asepFiniteRangeMarkedRate D p i (z v)
  let m:=fun (i:{z:Site // z∈D}) (v:ℝ)=>2*w i*((M i).1 (z v)).re
  let e:=fun (v:ℝ)=>(C.1 (z v)).re
  have hI (G:(asepFiniteRangeMarkedSupClosure D)):IntervalIntegrable (fun v:ℝ=>(G.1 (z v)).re) volume 0 (t:ℝ):=by
    change IntervalIntegrable (fun v:ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) volume 0 (t:ℝ)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(t:ℝ) from t.2)]
    have hm:Measurable (fun v:ℝ=>(G.1 (z v)).re):=by
      simpa only [zero_add] using (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D 0 G).comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  have hf (i:{z:Site // z∈D}):IntervalIntegrable (f i) volume 0 (t:ℝ):=by
    have HH:=asepFiniteRangeMarkedRateIntervalIntegrable D p hp i 0 t a
    exact (by simpa only [zero_add] using HH.const_mul (w i^2))
  have hm (i:{z:Site // z∈D}):IntervalIntegrable (m i) volume 0 (t:ℝ):=(hI (M i)).const_mul _
  have he:IntervalIntegrable e volume 0 (t:ℝ):=hI C
  have hfs:IntervalIntegrable (fun v=>∑i:{z:Site // z∈D},f i v) volume 0 (t:ℝ):=actualPalmIntervalIntegrableFiniteSum univ f 0 _ (fun i _=>hf i)
  have hms:IntervalIntegrable (fun v=>∑i:{z:Site // z∈D},m i v) volume 0 (t:ℝ):=actualPalmIntervalIntegrableFiniteSum univ m 0 _ (fun i _=>hm i)
  have hDen (v:ℝ):asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal)=
    (∑i:{z:Site // z∈D},f i v)+(∑i:{z:Site // z∈D},m i v)+e v:=by
    rw [asepFiniteRangeMarkedWeightedCorrectedCylinderDensityExpansion D ρ p k V g hR]
    unfold f m e M C w
    simp_rw [asepFiniteRangeMarkedMixedBracketObsEval D ρ hρ hρ1 p _ V g hg,asepFiniteRangeMarkedCylinderBracketObsEval D ρ hρ hρ1 p V g hg hR]
    rfl
  simp_rw [hDen]
  rw [intervalIntegral.integral_add (hfs.add hms) he,intervalIntegral.integral_add hfs hms,intervalIntegral.integral_finset_sum (fun i _=>hf i),intervalIntegral.integral_finset_sum (fun i _=>hm i)]
  have hF (i:{z:Site // z∈D}):(∫v in 0..(t:ℝ),f i v)=w i^2*asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
    unfold f asepFiniteRangeMarkedIntegratedRate
    rw [intervalIntegral.integral_const_mul];simp only [zero_add];rfl
  have hM (i:{z:Site // z∈D}):(∫v in 0..(t:ℝ),m i v)=2*w i*asepFiniteRangeMarkedSupIntegrated D (M i) 0 t a:=by
    unfold m asepFiniteRangeMarkedSupIntegrated
    rw [intervalIntegral.integral_const_mul];simp only [zero_add];rfl
  have hE:(∫v in 0..(t:ℝ),e v)=asepFiniteRangeMarkedSupIntegrated D C 0 t a:=by unfold e asepFiniteRangeMarkedSupIntegrated;simp only [zero_add];rfl
  simp_rw [hF,hM,hE]
  unfold asepFiniteRangeMarkedWeightedCorrectedCylinderBracket
  rw [hEnv t]
  have hDiag (i:{z:Site // z∈D}):(∑j:{z:Site // z∈D},w i*w j*asepFiniteRangeMarkedRawCountBracket D p i j t a)=w i^2*asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
    rw [Finset.sum_eq_single i]
    · unfold asepFiniteRangeMarkedRawCountBracket;rw [if_pos rfl,hRaw i t];ring
    · intro j _ hj;unfold asepFiniteRangeMarkedRawCountBracket;rw [if_neg (Ne.symm hj),mul_zero]
    · simp
  change (∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},w i*w j*asepFiniteRangeMarkedRawCountBracket D p i j t a)+(∑i:{z:Site // z∈D},2*w i*asepFiniteRangeMarkedMixedBracket D ρ p i V g t a)+_ =_
  simp_rw [hDiag,hMix]
  rfl

#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderBracketIntegralAE
end
end ASEPTwoPin
