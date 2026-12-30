import ASEP1DInitialBernoulliCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2800000
theorem initialBernoulliChar_taylor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ) (w:ℝ):
    ‖initialBernoulliChar ρ hρ hρ1 x w-(1-((ρ*(1-ρ)*w^2/2:ℝ):ℂ))‖≤4*|w|^3:=by
  let μ:=palmMeasure ρ hρ hρ1
  let X:=fun η=>labCenteredOcc ρ η x
  let f:=fun η=>asepCharacteristicPhase (w*X η)
  let g:=fun η:ℤ→Bool=>(1:ℂ)+((w*X η:ℝ):ℂ)*Complex.I-((w*X η:ℝ):ℂ)^2/2
  have hX:Measurable X:=labCenteredOcc_measurable ρ x
  have hBound:∀η,|X η|≤1:=fun η=>labCenteredOcc_bound ρ hρ hρ1 η x
  have hIp:Integrable (fun η=>w*X η) μ:=by
    apply Integrable.of_bound (measurable_const.mul hX).stronglyMeasurable.aestronglyMeasurable |w|
    exact Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hBound η)
  have hIq:Integrable (fun η=>(w*X η)^2) μ:=by
    apply Integrable.of_bound ((measurable_const.mul hX).pow_const 2).stronglyMeasurable.aestronglyMeasurable (w^2)
    exact Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow];exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one (X η)).2 (hBound η))
  have hfM:Measurable f:=asepCharacteristicPhaseContinuous.measurable.comp (measurable_const.mul hX)
  have hfI:Integrable f μ:=Integrable.of_bound hfM.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun η=>by unfold f;rw [asepCharacteristicPhaseNorm])
  have hp:Integrable (fun η=>((w*X η:ℝ):ℂ)*Complex.I) μ:=hIp.ofReal.mul_const _
  have hq:Integrable (fun η=>((w*X η:ℝ):ℂ)^2/2) μ:=by simpa [Complex.ofReal_pow] using (hIq.ofReal.div_const (2:ℂ))
  have hgI:Integrable g μ:=((integrable_const _).add hp).sub hq
  have hG:(∫η,g η∂μ)=1-((ρ*(1-ρ)*w^2/2:ℝ):ℂ):=by
    let A:(ℤ→Bool)→ℂ:=fun _=>1
    let B:(ℤ→Bool)→ℂ:=fun η=>((w*X η:ℝ):ℂ)*Complex.I
    let C:(ℤ→Bool)→ℂ:=fun η=>((w*X η:ℝ):ℂ)^2/2
    change (∫η,(A+B-C) η∂μ)=_
    have hA:Integrable A μ:=integrable_const _
    have hB:Integrable B μ:=hp
    have hC:Integrable C μ:=hq
    change (∫η,(A+B) η-C η∂μ)=_
    rw [integral_sub (hA.add hB) hC]
    change (∫η,A η+B η∂μ)-(∫η,C η∂μ)=_
    rw [integral_add hA hB]
    unfold A B C
    rw [integral_const,integral_mul_const,integral_div]
    simp_rw [←Complex.ofReal_pow,integral_complex_ofReal]
    have h1:(∫η,w*X η∂μ)=0:=by rw [integral_const_mul];unfold X μ;rw [labCenteredOcc_mean];ring
    have h2:(∫η,(w*X η)^2∂μ)=w^2*(ρ*(1-ρ)):=by simp_rw [mul_pow,integral_const_mul];unfold X μ;rw [labCenteredOcc_sq_mean]
    rw [h1,h2]
    simp [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
    ring
  change ‖(∫η,f η∂μ)-_‖≤_
  rw [←hG,←integral_sub hfI hgI]
  apply (norm_integral_le_integral_norm _).trans
  have hR:∀η,‖f η-g η‖≤4*|w|^3:=by
    intro η
    apply (asepCharacteristicTaylorGlobal (w*X η)).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_le_of_le_one_right (abs_nonneg _) (hBound η)) 3) (by norm_num)
  have H:=integral_mono (hfI.sub hgI).norm (integrable_const (4*|w|^3)) hR
  simpa using H
theorem initialBernoulliChar_gaussian (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ) (w:ℝ) (hw:|w|≤1):
    ‖initialBernoulliChar ρ hρ hρ1 x w-(Real.exp (-(ρ*(1-ρ)*w^2/2)):ℂ)‖≤5*|w|^3:=by
  let q:=ρ*(1-ρ)*w^2/2
  have hq:0≤q:=by unfold q; exact div_nonneg (mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)) (sq_nonneg _)) (by norm_num)
  have hq2:q≤w^2:=by
    unfold q
    have H:ρ*(1-ρ)≤1:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right H (sq_nonneg w)]
  have hw2:w^2≤1:=(sq_le_one_iff_abs_le_one w).2 hw
  have hq1:|(-q)|≤1:=by rw [abs_neg,abs_of_nonneg hq];exact hq2.trans hw2
  have H:=Real.abs_exp_sub_one_sub_id_le hq1
  have J:‖(1-(q:ℂ))-(Real.exp (-q):ℂ)‖≤|w|^3:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have H':|1-q-Real.exp (-q)|≤q^2:=by rw [show 1-q-Real.exp (-q)= -(Real.exp (-q)-1-(-q)) by ring,abs_neg];simpa using H
    apply H'.trans
    have hqp:=pow_le_pow_left₀ hq hq2 2
    rw [←sq_abs w] at hqp
    have hP:|w|^2≤|w|:=by nlinarith [mul_nonneg (abs_nonneg w) (sub_nonneg.mpr hw)]
    nlinarith [mul_le_mul_of_nonneg_left hP (sq_nonneg |w|)]
  have H1:=norm_sub_le (initialBernoulliChar ρ hρ hρ1 x w) (1-(q:ℂ))
  have H2:=norm_sub_le (initialBernoulliChar ρ hρ hρ1 x w-(1-(q:ℂ))) ((Real.exp (-q):ℂ)-(1-(q:ℂ)))
  rw [show initialBernoulliChar ρ hρ hρ1 x w-(1-(q:ℂ))-((Real.exp (-q):ℂ)-(1-(q:ℂ)))=initialBernoulliChar ρ hρ hρ1 x w-(Real.exp (-q):ℂ) by ring,norm_sub_rev (Real.exp (-q):ℂ) (1-(q:ℂ))] at H2
  have H3:=initialBernoulliChar_taylor ρ hρ hρ1 x w
  change ‖initialBernoulliChar ρ hρ hρ1 x w-(Real.exp (-q):ℂ)‖≤_
  linarith
#print axioms initialBernoulliChar_taylor
#print axioms initialBernoulliChar_gaussian
end
end ASEP1D
