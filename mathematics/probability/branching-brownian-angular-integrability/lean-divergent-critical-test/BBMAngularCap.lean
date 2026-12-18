import BBMAngularOrlicz
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open scoped ENNReal NNReal
open MeasureTheory Set Filter Topology
noncomputable section
namespace BBMAngular

theorem cap_integral_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X→ℝ≥0) (hZ : Measurable Z) (Φ : ℝ→ℝ)
    (hΦ : ∀ x≥0,0≤Φ x) (U M : ℝ) (hU : 0<U) (hM : U≤M)
    (hMon : MonotoneOn (fun x=>Φ x/x) (Ici U))
    (hmean : ENNReal.ofReal (2*M)*μ univ≤∫⁻ x,(Z x:ℝ≥0∞) ∂μ) :
    ENNReal.ofReal (Φ M)*μ univ≤∫⁻ x,ENNReal.ofReal (Φ (Z x:ℝ)) ∂μ := by
  let r := Φ M/M
  have hM0 : 0<M := hU.trans_le hM
  have hr : 0≤r := div_nonneg (hΦ _ hM0.le) hM0.le
  have hId : r*M=Φ M := div_mul_cancel₀ _ hM0.ne'
  have hpt (x : X) : ENNReal.ofReal r*(Z x:ℝ≥0∞) ≤
      ENNReal.ofReal (Φ (Z x:ℝ))+ENNReal.ofReal (Φ M) := by
    rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul hr,
      ←ENNReal.ofReal_add (hΦ _ (NNReal.coe_nonneg _)) (hΦ _ hM0.le)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : M≤(Z x:ℝ)
    · have hh := (le_div_iff₀ (hM0.trans_le hx)).mp (hMon hM (hM.trans hx) hx)
      linarith [hΦ M hM0.le]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hx) hr
      linarith [hΦ (Z x:ℝ) (NNReal.coe_nonneg _)]
  have hG := lintegral_mono (μ:=μ) hpt
  rw [lintegral_const_mul'' _ (by fun_prop),lintegral_add_right _ measurable_const,lintegral_const] at hG
  have hm2 : ENNReal.ofReal r*ENNReal.ofReal (2*M)=2*ENNReal.ofReal (Φ M) := by
    rw [←ENNReal.ofReal_mul hr,show r*(2*M)=2*Φ M by linarith [hId],ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hh := (mul_le_mul_left' hmean (ENNReal.ofReal r)).trans hG
  rw [←mul_assoc,hm2,mul_assoc,two_mul] at hh
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne hh

#print axioms cap_integral_lower
end BBMAngular
