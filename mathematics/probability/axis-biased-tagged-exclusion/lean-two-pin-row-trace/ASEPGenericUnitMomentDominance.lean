import ASEPFiniteRangeMarkedCorrectedUnitIncrementBound
import ASEPGenericMartingaleRowMomentLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericUniformMomentDominance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Z:Ω→ℝ) (hX:AEStronglyMeasurable X μ) (hZ:Integrable (fun a=>(Z a)^4) μ)
    (hZ0:∀ᵐa∂μ,0≤Z a) (A H:ℝ) (hA:0≤A) (hbound:∀ᵐa∂μ,|X a|≤A*(Z a+1))
    (hH:(∫a,(Z a)^4 ∂μ)≤H) (r:ℕ) (hr:r≤4):
    Integrable (fun a=>|X a|^r) μ ∧
    (∫a,|X a|^r ∂μ)≤16*(1+A^4)*(H+1):=by
  let C:ℝ:=16*(1+A^4)
  have hC:0≤C:=by unfold C;positivity
  have hD:Integrable (fun a=>C*(Z a^4+1)) μ:=(hZ.add (integrable_const 1)).const_mul C
  have hb:∀ᵐa∂μ,|X a|^r≤C*(Z a^4+1):=by
    filter_upwards [hZ0,hbound] with a hz hx
    have hi:|X a|≤(max 1 A)*(max 1 (Z a+1)):=hx.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by linarith) (by positivity))
    have H0:1≤(max 1 A)*(max 1 (Z a+1)):=one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have H1:|X a|^r≤((max 1 A)*(max 1 (Z a+1)))^4:=(pow_le_pow_left₀ (abs_nonneg _) hi r).trans (pow_le_pow_right₀ H0 hr)
    have H2:(max 1 A)^4≤1+A^4:=by
      rcases le_total A 1 with ha|ha
      · rw [max_eq_left ha];nlinarith [show 0≤A^4 by positivity]
      · rw [max_eq_right ha];linarith
    have H3:(max 1 (Z a+1))^4≤16*(Z a^4+1):=by
      rw [max_eq_right (by linarith:1≤Z a+1)]
      rcases le_total (Z a) 1 with h|h
      · have H: (Z a+1)^4≤(2:ℝ)^4:=pow_le_pow_left₀ (by linarith) (by linarith) _
        nlinarith [show 0≤(Z a)^4 by positivity]
      · have H:(Z a+1)^4≤(2*Z a)^4:=pow_le_pow_left₀ (by linarith) (by linarith) _
        rw [mul_pow] at H
        norm_num at H
        linarith
    rw [mul_pow] at H1
    apply H1.trans
    unfold C
    have H:=mul_le_mul H2 H3 (by positivity) (by positivity)
    convert H using 1 <;> ring
  have hI:Integrable (fun a=>|X a|^r) μ:=hD.mono' (hX.norm.pow r) (hb.mono fun a ha=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg (X a)) r)];exact ha)
  refine ⟨hI,?_⟩
  calc
    _≤∫a,C*(Z a^4+1) ∂μ:=integral_mono_ae hI hD hb
    _=C*((∫a,Z a^4 ∂μ)+1):=by rw [integral_const_mul,integral_add hZ (integrable_const 1)];simp
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add_right hH _) hC

#print axioms asepGenericUniformMomentDominance
end
end ASEPTwoPin
