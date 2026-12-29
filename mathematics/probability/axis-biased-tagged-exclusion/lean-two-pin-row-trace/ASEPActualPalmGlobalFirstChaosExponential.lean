import ASEPActualPalmFirstChaosDense
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmFirstChaosFiniteLpExponential (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hdeg:∀B,B.card≠1→g B=0) (c M:ℝ) (hM:0≤M)
    (hN:‖actualPalmCylinderLp V g hg‖≤M) (hc:|c| *M≤Real.sqrt (ρ*(1-ρ))):
    (∫⁻η,ENNReal.ofReal (Real.exp (c*actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmCylinderLp V g hg) η))
      ∂actualPalmBernoulliMeasure ρ hρ hρ1)≤ENNReal.ofReal (Real.exp (c^2*M^2)):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualPalmSupCylinderClosedVector ρ s V g
  have hEq:∀ᵐη ∂μ,actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmCylinderLp V g hg) η=(F.1 η).re:=by
    rw [←actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg,actualPalmCloudBernoulliRealLpSup]
    exact MemLp.coeFn_toLp _
  have hMeas:Measurable (fun η=>Real.exp (c*(F.1 η).re)):=Real.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)))
  have hI:Integrable (fun η=>Real.exp (c*(F.1 η).re)) μ:=by
    apply Integrable.of_bound hMeas.aestronglyMeasurable (Real.exp (|c| *‖F‖))
    apply Eventually.of_forall
    intro η
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      _≤|c*(F.1 η).re|:=le_abs_self _
      _≤|c| *‖F‖:=by rw [abs_mul];exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)) (abs_nonneg _)
  change (∫⁻η,ENNReal.ofReal (Real.exp (c*actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmCylinderLp V g hg) η)) ∂μ)≤_
  have hEq':∀ᵐη ∂μ,ENNReal.ofReal (Real.exp (c*actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmCylinderLp V g hg) η))=ENNReal.ofReal (Real.exp (c*(F.1 η).re)):=by filter_upwards [hEq] with η hη;rw [hη]
  rw [lintegral_congr_ae hEq',←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>(Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  change (∫η,Real.exp (c*(actualCylinderEval ρ s V g η).re) ∂μ)≤_
  have H:=actualPalmFirstChaosFiniteExponential ρ hρ hρ1 V g hdeg c (fun x _=>by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left _ (abs_nonneg c)).trans hc
    exact (Complex.abs_re_le_norm (g {x})).trans ((lp.norm_apply_le_norm (by norm_num) (actualPalmCylinderLp V g hg) {x}).trans hN))
  apply H.trans
  apply Real.exp_le_exp.mpr
  simp_rw [mul_pow]
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((actualPalmFirstChaosCoefficientSquares V g hg).trans ((sq_le_sq₀ (norm_nonneg _) hM).mpr hN)) (sq_nonneg _)

theorem actualPalmFirstChaosGlobalExponential (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2)
    (hf:∀B,B.card≠1→f B=0) (c:ℝ) (hc:|c| *(‖f‖+1)≤Real.sqrt (ρ*(1-ρ))):
    (∫⁻η,ENNReal.ofReal (Real.exp (c*actualPalmCloudBernoulliRealLp ρ hρ hρ1 f η))
      ∂actualPalmBernoulliMeasure ρ hρ hρ1)≤ENNReal.ofReal (Real.exp (c^2*(‖f‖+1)^2)):=by
  obtain ⟨V,g,hg,hdeg,hN,hfN⟩:=actualPalmFirstChaosCylinderDense f hf
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let R:=actualPalmCloudBernoulliRealLp ρ hρ hρ1
  let F:=fun n=>R (actualPalmCylinderLp (V n) (g n) (hg n))
  have hF:Tendsto F atTop (𝓝 (R f)):=(actualPalmCloudBernoulliRealLpContinuous ρ hρ hρ1).continuousAt.tendsto.comp hfN
  obtain ⟨ns,hn,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hL:∀ᵐη ∂μ,liminf (fun n=>ENNReal.ofReal (Real.exp (c*F (ns n) η))) atTop=ENNReal.ofReal (Real.exp (c*R f η)):=by
    filter_upwards [hAE] with η hη
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hη))).liminf_eq
  change (∫⁻η,ENNReal.ofReal (Real.exp (c*R f η)) ∂μ)≤_
  rw [←lintegral_congr_ae hL]
  apply (lintegral_liminf_le' (fun n=>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul (Lp.aestronglyMeasurable (F (ns n))).aemeasurable)))).trans
  apply liminf_le_of_frequently_le
  · exact Frequently.of_forall fun n=>actualPalmFirstChaosFiniteLpExponential ρ hρ hρ1 (V (ns n)) (g (ns n)) (hg (ns n)) (hdeg (ns n)) c (‖f‖+1) (by positivity) (hN (ns n)) hc
  · exact ⟨0,Eventually.of_forall fun _=>zero_le _⟩

#print axioms actualPalmFirstChaosFiniteLpExponential
#print axioms actualPalmFirstChaosGlobalExponential
end
end ASEPTwoPin
