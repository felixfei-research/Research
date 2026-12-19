import ChargeProjectionContour
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set Metric MeasureTheory Complex
namespace CriticalChargeJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem circle_apply (F : ℂ→(H→L[ℂ] H)) (c : ℂ) (R : ℝ)
    (hF : CircleIntegrable F c R) (v : H) :
      (∮ w in C(c,R), F w) v = ∮ w in C(c,R), F w v := by
  let L : (H→L[ℂ] H)→L[ℂ] H := ContinuousLinearMap.apply ℂ H v
  have hi := (L.intervalIntegral_comp_comm hF.out).symm
  change (∫ θ in (0:ℝ)..2*Real.pi, deriv (circleMap c R) θ • F (circleMap c R θ)) v = _
  simpa [circleIntegral,L] using hi

theorem circle_const_vector (v : H) (c : ℂ) (R : ℝ) (hR : 0≤R) :
    (∮ _w in C(c,R),v) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
    continuous_const.continuousOn (fun _ _ => differentiableAt_const _)

theorem contour_intertwines_pencil {D : Type*} [AddCommGroup D] [Module ℂ D]
    (J A W : D→ₗ[ℂ] H) (F : ℂ→(H→L[ℂ] H)) (c z : ℂ) {R : ℝ} (hR : 0≤R)
    (hF : CircleIntegrable F c R) (hT : CircleIntegrable (fun w => w • F w) c R)
    (hId : ∀ w∈sphere c R, ∀ v, F w (A v+z • W v)=w • F w (J v)-J v) (v : D) :
    contourMoment F c R 0 (A v+z • W v) = contourMoment F c R 1 (J v) := by
  let G := fun w => w • F w (J v)
  have hG : CircleIntegrable G c R := by
    let L : (H→L[ℂ] H)→L[ℂ] H := ContinuousLinearMap.apply ℂ H (J v)
    obtain ⟨hA,hB⟩ := hT
    exact ⟨by simpa [L,G] using L.integrable_comp hA,by simpa [L,G] using L.integrable_comp hB⟩
  have hconst : CircleIntegrable (fun _w : ℂ => J v) c R := continuous_const.continuousOn.circleIntegrable hR
  simp only [contourMoment,pow_zero,one_smul,pow_one,ContinuousLinearMap.smul_apply]
  rw [circle_apply F c R hF,circle_apply _ c R hT]
  change (2*Real.pi*Complex.I : ℂ)⁻¹ • (∮ w in C(c,R), F w (A v+z • W v)) =
    (2*Real.pi*Complex.I : ℂ)⁻¹ • (∮ w in C(c,R), G w)
  rw [circleIntegral.integral_congr hR (g:=fun w=>G w-J v) (fun w hw=>hId w hw v),
    circleIntegral.integral_sub hG hconst,circle_const_vector _ _ _ hR,sub_zero]

end CriticalChargeJets
