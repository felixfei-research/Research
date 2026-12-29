import ASEPActualPalmMarkedCorrectedCylinderDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmIntervalIntegrableFiniteSum {ι:Type*} (S:Finset ι) (f:ι→ℝ→ℝ) (l u:ℝ)
    (h:∀i∈S,IntervalIntegrable (f i) volume l u):
    IntervalIntegrable (fun v=>∑i∈S,f i v) volume l u:=by
  induction S using Finset.induction_on with
  | empty=>simpa using (intervalIntegrable_const (c:=(0:ℝ)) (μ:=volume) (a:=l) (b:=u))
  | insert i S hi ih=>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem actualPalmMarkedCorrectedCylinderBracketIntegralAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedCorrectedCylinderBracket ρ p k V g t a=
        ∫v in 0..(t:ℝ),actualPalmMarkedCorrectedCylinderDensity ρ p k V g (actualPalmMarkedEnvRegularization a v.toNNReal):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have hRaw:∀ᵐa∂μ,∀i:Fin 4,∀t:NNReal,actualPalmMarkedAdaptedCumulativeRate p i t a=actualPalmMarkedIntegratedRate p i 0 t a:=by
    rw [ae_all_iff];exact fun i=>actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i
  have hMix:∀ᵐa∂μ,∀i:Fin 4,∀t:NNReal,actualPalmMarkedMixedBracket ρ p i V g t a=actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) 0 t a:=by
    rw [ae_all_iff];exact fun i=>actualPalmMarkedMixedBracketExactAE ρ hρ hρ1 p hp hpos i V g
  filter_upwards [hRaw,hMix,actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a hRaw hMix hEnv
  intro t
  let w:=actualPalmMarkedAxisJumpWeight k
  let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  let C:=actualPalmMarkedCylinderBracketObs ρ p V g
  let M:=fun i=>actualPalmMarkedMixedBracketObs ρ p i V g
  let z:=fun (v:ℝ)=>actualPalmMarkedJointRegularization a v.toNNReal
  let f:=fun (i:Fin 4) (v:ℝ)=>w i^2*actualPalmMarkedRate p i (z v)
  let m:=fun (i:Fin 4) (v:ℝ)=>2*w i*((M i).1 (z v)).re
  let e:=fun (v:ℝ)=>(C.1 (z v)).re
  have hI (G:actualPalmMarkedSupClosure):IntervalIntegrable (fun v:ℝ=>(G.1 (z v)).re) volume 0 (t:ℝ):=by
    change IntervalIntegrable (fun v:ℝ=>(G.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re) volume 0 (t:ℝ)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(t:ℝ) from t.2)]
    have hm:Measurable (fun v:ℝ=>(G.1 (z v)).re):=by
      simpa only [zero_add] using (actualPalmMarkedJointSupTimeEvalMeasurable 0 G).comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  have hf (i:Fin 4):IntervalIntegrable (f i) volume 0 (t:ℝ):=by
    have HH:=actualPalmMarkedRateIntervalIntegrable p hp i 0 t a
    exact (by simpa only [zero_add] using HH.const_mul (w i^2))
  have hm (i:Fin 4):IntervalIntegrable (m i) volume 0 (t:ℝ):=(hI (M i)).const_mul _
  have he:IntervalIntegrable e volume 0 (t:ℝ):=hI C
  have hfs:IntervalIntegrable (fun v=>∑i:Fin 4,f i v) volume 0 (t:ℝ):=actualPalmIntervalIntegrableFiniteSum univ f 0 _ (fun i _=>hf i)
  have hms:IntervalIntegrable (fun v=>∑i:Fin 4,m i v) volume 0 (t:ℝ):=actualPalmIntervalIntegrableFiniteSum univ m 0 _ (fun i _=>hm i)
  have hDen (v:ℝ):actualPalmMarkedCorrectedCylinderDensity ρ p k V g (actualPalmMarkedEnvRegularization a v.toNNReal)=
    (∑i:Fin 4,f i v)+(∑i:Fin 4,m i v)+e v:=by
    rw [actualPalmMarkedCorrectedCylinderDensityExpansion ρ p k V g hR]
    unfold f m e M C w
    simp_rw [actualPalmMarkedMixedBracketObsEval ρ hρ hρ1 p _ V g hg,actualPalmMarkedCylinderBracketObsEval ρ hρ hρ1 p V g hg hR]
    rfl
  simp_rw [hDen]
  rw [intervalIntegral.integral_add (hfs.add hms) he,intervalIntegral.integral_add hfs hms,intervalIntegral.integral_finset_sum (fun i _=>hf i),intervalIntegral.integral_finset_sum (fun i _=>hm i)]
  have hF (i:Fin 4):(∫v in 0..(t:ℝ),f i v)=w i^2*actualPalmMarkedIntegratedRate p i 0 t a:=by
    unfold f actualPalmMarkedIntegratedRate
    rw [intervalIntegral.integral_const_mul];simp only [zero_add];rfl
  have hM (i:Fin 4):(∫v in 0..(t:ℝ),m i v)=2*w i*actualPalmMarkedSupIntegrated (M i) 0 t a:=by
    unfold m actualPalmMarkedSupIntegrated
    rw [intervalIntegral.integral_const_mul];simp only [zero_add];rfl
  have hE:(∫v in 0..(t:ℝ),e v)=actualPalmMarkedSupIntegrated C 0 t a:=by unfold e actualPalmMarkedSupIntegrated;simp only [zero_add];rfl
  simp_rw [hF,hM,hE]
  unfold actualPalmMarkedCorrectedCylinderBracket
  rw [hEnv t]
  have hDiag (i:Fin 4):(∑j:Fin 4,w i*w j*actualPalmMarkedRawCountBracket p i j t a)=w i^2*actualPalmMarkedIntegratedRate p i 0 t a:=by
    rw [Finset.sum_eq_single i]
    · unfold actualPalmMarkedRawCountBracket;rw [if_pos rfl,hRaw i t];ring
    · intro j _ hj;unfold actualPalmMarkedRawCountBracket;rw [if_neg (Ne.symm hj),mul_zero]
    · simp
  change (∑i:Fin 4,∑j:Fin 4,w i*w j*actualPalmMarkedRawCountBracket p i j t a)+(∑i:Fin 4,2*w i*actualPalmMarkedMixedBracket ρ p i V g t a)+_ =_
  simp_rw [hDiag,hMix]
  rfl

#print axioms actualPalmIntervalIntegrableFiniteSum
#print axioms actualPalmMarkedCorrectedCylinderBracketIntegralAE
end
end ASEPTwoPin
