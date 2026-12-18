import CapIntegrability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory Set
noncomputable section
namespace SphericalFH

theorem norm_rpow_integral_ball (R γ : ℝ) (hR : 0 < R) (hγ : γ < 2) :
    (∫ z in Metric.ball (0:ℂ) R, ‖z‖^(-γ)) =
      (R^(2-γ)/(2-γ)) * (2*Real.pi) := by
  have e : (∫ z in Metric.ball (0:ℂ) R, ‖z‖^(-γ)) =
      ∫ z : ℂ, (Metric.ball (0:ℂ) R).indicator (fun z : ℂ => ‖z‖^(-γ)) z := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
  rw [e, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ((Iio R).indicator (fun r : ℝ => r^(1-γ)) p.1) * 1 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by simp [abs_of_pos hr]
      change p.1 • (Metric.ball (0:ℂ) R).indicator (fun z=>‖z‖^(-γ)) (Complex.polarCoord.symm p) =
        ((Iio R).indicator (fun r : ℝ => r^(1-γ)) p.1) * 1
      by_cases hh : p.1 < R
      · have hm : Complex.polarCoord.symm p ∈ Metric.ball (0:ℂ) R := by
          simpa only [Metric.mem_ball,dist_zero_right,hnorm] using hh
        rw [indicator_of_mem hm, indicator_of_mem (show p.1 ∈ Iio R from hh), hnorm, smul_eq_mul,mul_one]
        calc
          _ = p.1 ^ (1:ℝ) * p.1 ^ (-γ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hr]; ring_nf
      · have hm : Complex.polarCoord.symm p ∉ Metric.ball (0:ℂ) R := by
          simpa only [Metric.mem_ball,dist_zero_right,hnorm] using hh
        rw [indicator_of_notMem hm, indicator_of_notMem (show p.1 ∉ Iio R from hh),smul_zero,zero_mul]
    _ = _ := by
      rw [MeasureTheory.Measure.volume_eq_prod,setIntegral_prod_mul
        ((Iio R).indicator (fun r : ℝ => r^(1-γ))) (fun _ : ℝ => (1:ℝ))]
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
      rw [integral_rpow (Or.inl (by linarith : -1 < 1-γ))]
      have H : (1-γ)+1 = 2-γ := by ring
      rw [H,Real.zero_rpow (by linarith : 2-γ ≠ 0),sub_zero]
      simp [integral_const,Measure.real,Real.volume_Ioo,Real.pi_pos.le]
      ring_nf
      simp

theorem integrable_norm_rpow_near_zero (R γ : ℝ) (hR : 0 < R) (hγ : γ < 2) :
    IntegrableOn (fun z : ℂ => ‖z‖^(-γ)) (Metric.ball (0:ℂ) R) := by
  by_contra H
  have hv := norm_rpow_integral_ball R γ hR hγ
  rw [integral_undef H] at hv
  exact (mul_pos (div_pos (Real.rpow_pos_of_pos hR _) (by linarith)) (by positivity)).ne' hv.symm

#print axioms integrable_norm_rpow_near_zero
end SphericalFH
end

noncomputable section
namespace SphericalFH
open MeasureTheory Set

set_option maxHeartbeats 800000 in
theorem integrable_norm_rpow_near (c : ℂ) (R γ : ℝ) (hR : 0 < R) (hγ : γ < 2) :
    IntegrableOn (fun z : ℂ => ‖z-c‖^(-γ)) (Metric.ball c R) := by
  let e : ℂ ≃ᵐ ℂ := MeasurableEquiv.addRight (-c)
  have hp : MeasurePreserving e (volume : Measure ℂ) volume := by
    change MeasurePreserving (fun z : ℂ => z + -c) (volume : Measure ℂ) volume
    exact measurePreserving_add_right _ (-c)
  have H := integrable_norm_rpow_near_zero R γ hR hγ
  have hpre : e ⁻¹' Metric.ball (0:ℂ) R = Metric.ball c R := by
    ext z
    rw [mem_preimage,Metric.mem_ball,Metric.mem_ball,dist_zero_right]
    change ‖z + -c‖ < R ↔ dist z c < R
    simp [dist_eq_norm,sub_eq_add_neg]
  rw [← hpre]
  have HH := (hp.integrableOn_comp_preimage e.measurableEmbedding
    (f := fun z : ℂ => ‖z‖ ^ (-γ)) (s := Metric.ball (0:ℂ) R)).2 H
  exact HH
#print axioms integrable_norm_rpow_near
end SphericalFH
end
