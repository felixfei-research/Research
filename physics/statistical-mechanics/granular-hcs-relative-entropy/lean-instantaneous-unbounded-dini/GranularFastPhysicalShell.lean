import GranularFastExplosion
import GranularFastEntropy
import GranularThirdMomentMain

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def shellScore (η : Vel→ℝ) (v : Vel) :=
  3*η v+(fderiv ℝ η v) v

theorem shell_drift_bound_actual {g η B : Vel→ℝ} {c K U : ℝ}
    (hc : 0<c) (hK : 0≤K)
    (hgL : ∀ v,c*Real.exp (-K*‖v‖)≤g v) (hgU : ∀ v,g v≤U)
    (hD : ∀ v,2<‖v‖ → shellScore η v=0)
    (hI : ThirdMomentProfile (shellScore η)) (hgm : Measurable g)
    (hIBP : ∀ R≥1, (∫ v,dilate R η v*B v) =
      ∫ v,Real.log (g v)*dilate R (shellScore η) v) :
    ∃ C≥0,∀ R≥1, |∫ v,dilate R η v*B v|≤C*(1+R) := by
  let A := |Real.log c|+|Real.log U|+2*K
  let C := A*(∫ v,|shellScore η v|)
  have hA : 0≤A := by dsimp [A]; positivity
  have hC : 0≤C := mul_nonneg hA (integral_nonneg (fun _=>abs_nonneg _))
  refine ⟨C,hC,fun R hR=>?_⟩
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hR3 : 0≤(R^3)⁻¹ := inv_nonneg.mpr (pow_nonneg hR0.le _)
  have hPt (v : Vel) : |Real.log (g v)*dilate R (shellScore η) v|≤
      A*(1+R)*dilate R (fun w=>|shellScore η w|) v := by
    have hLPos : 0<c*Real.exp (-K*‖v‖) := by positivity
    have hg0 : 0<g v := hLPos.trans_le (hgL v)
    by_cases hV : ‖v‖≤2*R
    · have hl := Real.log_le_log hLPos (hgL v)
      rw [Real.log_mul hc.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
      have hu := Real.log_le_log hg0 (hgU v)
      have hw : |Real.log (g v)|≤A*(1+R) := by
        rw [abs_le]
        dsimp [A]
        have hk := mul_le_mul_of_nonneg_left hV hK
        have h₁ := mul_nonneg (abs_nonneg (Real.log c)) hR0.le
        have h₂ := mul_nonneg (abs_nonneg (Real.log U)) hR0.le
        constructor <;> nlinarith only [hl,hu,hk,h₁,h₂,hK,
          neg_abs_le (Real.log c),le_abs_self (Real.log U),abs_nonneg (Real.log c),
          abs_nonneg (Real.log U),mul_nonneg hK hR0.le]
      unfold dilate
      rw [abs_mul,abs_mul,abs_of_nonneg hR3]
      exact mul_le_mul_of_nonneg_right hw (mul_nonneg hR3 (abs_nonneg _)) |>.trans_eq (by ring)
    · have hv : 2<‖R⁻¹ • v‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR0)]
        simpa [mul_comm] using (lt_inv_mul_iff₀ hR0).mpr (show R*2 < ‖v‖ by linarith [lt_of_not_ge hV])
      simp [dilate,hD _ hv]
  have hi : Integrable (dilate R (fun v=>|shellScore η v|)) volume :=
    density_integrable ((show ThirdMomentProfile (fun v=>|shellScore η v|) from
      ⟨continuous_abs.measurable.comp hI.meas,by simpa [thirdMomentIntegrable,abs_abs] using hI.third⟩).dilate R hR0)
  have hAbsEq : ∫ v, dilate R (fun v=>|shellScore η v|) v = ∫ v,|shellScore η v| := by
    rw [←moment_zero,moment_dilate hR0,pow_zero,one_mul,moment_zero]
  have hmaj : Integrable (fun v=>A*(1+R)*dilate R (fun v=>|shellScore η v|) v) volume := hi.const_mul _
  have hInt : Integrable (fun v=>Real.log (g v)*dilate R (shellScore η) v) volume :=
    hmaj.mono' ((hgm.log.mul (hI.dilate R hR0).meas).aestronglyMeasurable)
      (ae_of_all _ fun v=>by rw [Real.norm_eq_abs]; exact hPt v)
  rw [hIBP R hR,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hInt.norm hmaj (fun v=>by
    rw [Real.norm_eq_abs]; exact hPt v)).trans_eq ?_)
  rw [integral_const_mul,hAbsEq]
  dsimp [C]
  ring

lemma shell_third_moment_positive {η : Vel→ℝ} (hη : ThirdMomentProfile η)
    (hN : ∀ v,0≤η v) (hS : ∀ v, ‖v‖<1→η v=0) (hM : moment 0 η=1) :
    0<thirdMom η := by
  have h : (∫ v,η v)≤thirdMom η := by
    apply integral_mono (density_integrable hη) (moment_integrable hη (by decide : 3≤3))
    intro v
    by_cases hv : ‖v‖<1
    · simp [hS v hv]
    · exact le_mul_of_one_le_right (hN v) (one_le_pow₀ (le_of_not_gt hv))
  rw [←moment_zero,hM] at h
  exact zero_lt_one.trans_le h

end GranularLocal
