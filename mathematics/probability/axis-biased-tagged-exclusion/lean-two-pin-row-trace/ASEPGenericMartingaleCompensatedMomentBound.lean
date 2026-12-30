import ASEPGenericMartingaleSquareIncrement
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericCompensatedMomentBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (x d:Ω→ℝ) (C K s:ℝ) (hC:0≤C) (hK:0≤K) (hs:0≤s)
    (hx1:Integrable (fun a=>|x a|) μ) (hx3:Integrable (fun a=>|x a|^3) μ)
    (hdm:AEStronglyMeasurable d μ) (hd:∀ᵐa∂μ,0≤d a∧d a≤K*s^2)
    (h1:(∫a,|x a| ∂μ)≤C*s) (h3:(∫a,|x a|^3 ∂μ)≤C*s^3):
    Integrable (fun a=>4*|x a|^3+4*d a*|x a|+(d a)^2) μ ∧
    (∫a,4*|x a|^3+4*d a*|x a|+(d a)^2 ∂μ)≤4*C*s^3+4*K*C*s^3+K^2*s^4:=by
  have hdA:∀ᵐa∂μ,‖d a‖≤K*s^2:=hd.mono fun a ha=>by rw [Real.norm_eq_abs,abs_of_nonneg ha.1];exact ha.2
  have hdx:Integrable (fun a=>d a*|x a|) μ:=hx1.bdd_mul' hdm (by simpa [Real.norm_eq_abs] using hdA)
  have hd2:Integrable (fun a=>(d a)^2) μ:=Integrable.of_bound (hdm.pow 2) ((K*s^2)^2) (hd.mono fun a ha=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ ha.1 ha.2 2)
  have hdI:(∫a,d a*|x a| ∂μ)≤K*s^2*(∫a,|x a| ∂μ):=by
    rw [←integral_const_mul]
    apply integral_mono_ae hdx (hx1.const_mul _)
    filter_upwards [hd] with a ha
    exact mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)
  have hdII:(∫a,(d a)^2 ∂μ)≤(K*s^2)^2:=by
    have H: (∫a,(d a)^2 ∂μ)≤∫a,(K*s^2)^2 ∂μ:=integral_mono_ae hd2 (integrable_const _) (hd.mono fun _ ha=>pow_le_pow_left₀ ha.1 ha.2 2)
    simpa using H
  have hdx4:Integrable (fun a=>4*d a*|x a|) μ:=by simpa only [mul_assoc] using hdx.const_mul 4
  have hx34:Integrable (fun a=>4*|x a|^3) μ:=hx3.const_mul 4
  have hI:Integrable (fun a=>4*|x a|^3+4*d a*|x a|+(d a)^2) μ:=(hx34.add hdx4).add hd2
  refine ⟨hI,?_⟩
  have hsum:Integrable (fun a=>4*|x a|^3+4*d a*|x a|) μ:=hx34.add hdx4
  rw [integral_add hsum hd2,integral_add hx34 hdx4]
  simp_rw [mul_assoc (4:ℝ)]
  rw [integral_const_mul,integral_const_mul]
  have hdB:=hdI.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hK (sq_nonneg _)))
  calc
    _≤4*(C*s^3)+4*(K*s^2*(C*s))+(K*s^2)^2:=by gcongr
    _=_:=by ring

#print axioms asepGenericCompensatedMomentBound
end
end ASEPTwoPin
