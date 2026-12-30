import ASEP1DGenericCompensatedInitialRow
open Classical Finset BigOperators MeasureTheory Set Filter Topology ProbabilityTheory ENNReal
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4500000
theorem genericCharacteristicInitialUnweight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (χ:Ω→ℂ) (q:Ω→ℝ) (hχ:AEStronglyMeasurable χ μ) (hq:AEStronglyMeasurable q μ)
    (hNorm:∀ᵐa∂μ,‖χ a‖≤1) (Z:Ω→ℂ) (hZI:Integrable Z μ) (B Q:ℝ) (hQ:Q≤B) (hqB:∀ᵐa∂μ,q a≤B)
    (hE:Integrable (fun a=>|q a-Q|) μ):
    ‖(∫a,χ a ∂μ)-(Real.exp (-Q):ℂ)*(∫a,Z a∂μ)‖≤Real.exp (-Q)*
      (‖(∫a,χ a*Complex.exp (q a:ℂ) ∂μ)-(∫a,Z a∂μ)‖+Real.exp B*(∫a,|q a-Q| ∂μ)):=by
  let F:=fun a=>χ a*Complex.exp (q a:ℂ)
  have hχI:Integrable χ μ:=Integrable.of_bound hχ 1 hNorm
  have hFI:Integrable F μ:=by
    refine Integrable.of_bound (hχ.mul (Complex.continuous_exp.comp_aestronglyMeasurable (Complex.continuous_ofReal.comp_aestronglyMeasurable hq))) (Real.exp B) ?_
    filter_upwards [hNorm,hqB] with a ha hb
    unfold F
    rw [norm_mul,Complex.norm_exp_ofReal]
    exact (mul_le_mul ha (Real.exp_le_exp.mpr hb) (Real.exp_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hQI:Integrable (fun a=>χ a*Complex.exp (Q:ℂ)) μ:=hχI.mul_const _
  have Hdiff:‖(∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-(∫a,F a ∂μ)‖≤
      Real.exp B*(∫a,|q a-Q| ∂μ):=by
    rw [←integral_sub hQI hFI,←integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hQI.sub hFI).norm (hE.const_mul _)
    filter_upwards [hNorm,hqB] with a ha hb
    change ‖χ a*Complex.exp (Q:ℂ)-χ a*Complex.exp (q a:ℂ)‖≤_
    rw [←mul_sub,norm_mul,←Complex.ofReal_exp,←Complex.ofReal_exp,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by rw [one_mul];exact asepRealExpUpperBoundLipschitz B (q a) Q hb hQ)
  have Hsum:‖(∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-(∫a,Z a∂μ)‖≤
      ‖(∫a,F a ∂μ)-(∫a,Z a∂μ)‖+Real.exp B*(∫a,|q a-Q| ∂μ):=by
    have He:(∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-(∫a,Z a∂μ)=
        ((∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-(∫a,F a ∂μ))+((∫a,F a ∂μ)-(∫a,Z a∂μ)):=by ring
    rw [He]
    exact (norm_add_le _ _).trans (by simpa only [add_comm] using add_le_add_right Hdiff ‖(∫a,F a ∂μ)-(∫a,Z a∂μ)‖)
  rw [integral_mul_const,←Complex.ofReal_exp] at Hsum
  have H1:(∫a,χ a ∂μ)-(Real.exp (-Q):ℂ)*(∫a,Z a∂μ)=
      (Real.exp (-Q):ℂ)*((∫a,χ a ∂μ)*(Real.exp Q:ℂ)-(∫a,Z a∂μ)):=by
    have h: (Real.exp (-Q):ℂ)*(Real.exp Q:ℂ)=1:=by rw [←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
    linear_combination -(∫a,χ a ∂μ)*(h)
  rw [H1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left Hsum (Real.exp_nonneg _)

#print axioms genericCharacteristicInitialUnweight
end
end ASEP1D
