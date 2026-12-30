import ASEPGenericMartingaleCompensatedRow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepRealExpUpperBoundLipschitz (B x y:ℝ) (hx:x≤B) (hy:y≤B):
    |Real.exp x-Real.exp y|≤Real.exp B*|x-y|:=by
  have H:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=Real.exp) (f':=Real.exp) (s:=Set.Iic B) (x:=y) (y:=x) (C:=Real.exp B)
    (fun z _=>(Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)];exact Real.exp_le_exp.mpr hz)
    (convex_Iic B) hy hx
  simpa [Real.norm_eq_abs] using H

theorem asepGenericCharacteristicUnweight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (χ:Ω→ℂ) (q:Ω→ℝ) (hχ:AEStronglyMeasurable χ μ) (hq:AEStronglyMeasurable q μ)
    (hNorm:∀ᵐa∂μ,‖χ a‖=1) (B Q:ℝ) (hQ:Q≤B) (hqB:∀ᵐa∂μ,q a≤B)
    (hE:Integrable (fun a=>|q a-Q|) μ):
    ‖(∫a,χ a ∂μ)-(Real.exp (-Q):ℂ)‖≤Real.exp (-Q)*
      (‖(∫a,χ a*Complex.exp (q a:ℂ) ∂μ)-1‖+Real.exp B*(∫a,|q a-Q| ∂μ)):=by
  let F:=fun a=>χ a*Complex.exp (q a:ℂ)
  have hχI:Integrable χ μ:=Integrable.of_bound hχ 1 (hNorm.mono fun _ h=>h.le)
  have hFI:Integrable F μ:=by
    refine Integrable.of_bound (hχ.mul (Complex.continuous_exp.comp_aestronglyMeasurable (Complex.continuous_ofReal.comp_aestronglyMeasurable hq))) (Real.exp B) ?_
    filter_upwards [hNorm,hqB] with a ha hb
    unfold F
    rw [norm_mul,ha,one_mul,Complex.norm_exp_ofReal]
    exact Real.exp_le_exp.mpr hb
  have hQI:Integrable (fun a=>χ a*Complex.exp (Q:ℂ)) μ:=hχI.mul_const _
  have Hdiff:‖(∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-(∫a,F a ∂μ)‖≤
      Real.exp B*(∫a,|q a-Q| ∂μ):=by
    rw [←integral_sub hQI hFI,←integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hQI.sub hFI).norm (hE.const_mul _)
    filter_upwards [hNorm,hqB] with a ha hb
    change ‖χ a*Complex.exp (Q:ℂ)-χ a*Complex.exp (q a:ℂ)‖≤_
    rw [←mul_sub,norm_mul,ha,one_mul,←Complex.ofReal_exp,←Complex.ofReal_exp,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact asepRealExpUpperBoundLipschitz B (q a) Q hb hQ
  have Hsum:‖(∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-1‖≤
      ‖(∫a,F a ∂μ)-1‖+Real.exp B*(∫a,|q a-Q| ∂μ):=by
    have He:(∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-1=
        ((∫a,χ a*Complex.exp (Q:ℂ) ∂μ)-(∫a,F a ∂μ))+((∫a,F a ∂μ)-1):=by ring
    rw [He]
    exact (norm_add_le _ _).trans (by simpa only [add_comm] using add_le_add_right Hdiff ‖(∫a,F a ∂μ)-1‖)
  rw [integral_mul_const,←Complex.ofReal_exp] at Hsum
  have H1:(∫a,χ a ∂μ)-(Real.exp (-Q):ℂ)=
      (Real.exp (-Q):ℂ)*((∫a,χ a ∂μ)*(Real.exp Q:ℂ)-1):=by
    have h: (Real.exp (-Q):ℂ)*(Real.exp Q:ℂ)=1:=by rw [←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
    linear_combination -(∫a,χ a ∂μ)*(h)
  rw [H1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left Hsum (Real.exp_nonneg _)

#print axioms asepRealExpUpperBoundLipschitz
#print axioms asepGenericCharacteristicUnweight
end
end ASEPTwoPin
