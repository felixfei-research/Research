import ASEP1DReadyPolynomialStrata
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem set_lintegral_power_bound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (f:α→ℝ) (hf:MemLp f 2 μ)
    (E:Set α) (r:ℝ) (hr:0<r) (hr2:r<2) (D:ℝ) (hD:0≤D)
    (hBound:(∫x in E,(f x)^2∂μ)≤D):
    (∫⁻x in E,‖f x‖ₑ^r∂μ)≤ENNReal.ofReal D ^ (r/2)*(μ E)^(1-r/2):=by
  let ν:=μ.restrict E
  have hfν:MemLp f 2 ν:=hf.mono_measure Measure.restrict_le_self
  have hI:Integrable (fun x=>(f x)^2) ν:=(memLp_two_iff_integrable_sq hfν.aestronglyMeasurable).mp hfν
  have hSq:(∫⁻x,‖f x‖ₑ^(2:ℝ)∂ν)=ENNReal.ofReal (∫x,(f x)^2∂ν):=by
    have h:=integral_eq_lintegral_of_nonneg_ae (μ:=ν) (Eventually.of_forall fun x=>sq_nonneg (f x)) hI.aestronglyMeasurable
    have H:(∫⁻x,ENNReal.ofReal ((f x)^2)∂ν)≠⊤:=(lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable (Eventually.of_forall fun x=>sq_nonneg (f x))).mpr hI
    rw [h,ENNReal.ofReal_toReal H]
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),Real.rpow_two,sq_abs]
  have hR:ENNReal.ofReal r≤2:=by exact (ENNReal.ofReal_le_iff_le_toReal (by norm_num: (2:ENNReal)≠⊤)).mpr (by simpa using hr2.le)
  have h:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=ν) hR hfν.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity:ENNReal.ofReal r≠0) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num:(2:ENNReal)≠0) (by norm_num:(2:ENNReal)≠⊤),ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofNat] at h
  rw [hSq,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  have H:=ENNReal.rpow_le_rpow h hr.le
  rw [←ENNReal.rpow_mul,div_mul_cancel₀ _ hr.ne',ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul] at H
  have e:(1/r-1/2)*r=1-r/2:=by field_simp
  rw [e,show (1/(2:ℝ))*r=r/2 by ring] at H
  exact H.trans (mul_le_mul_right' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hBound) (by positivity)) _)
#print axioms set_lintegral_power_bound
end
end ASEP1D
