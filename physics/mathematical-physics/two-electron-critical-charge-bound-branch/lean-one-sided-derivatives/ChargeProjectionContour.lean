import ChargeSandwichNeumann
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.CircleIntegral
open Set Metric MeasureTheory Complex
namespace CriticalChargeJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

noncomputable def contourMoment (F : ℂ→(H→L[ℂ] H)) (c : ℂ) (R : ℝ) (j : ℕ) :
    H→L[ℂ] H := (2*Real.pi*Complex.I : ℂ)⁻¹ • ∮ w in C(c,R), w^j • F w

theorem projection_difference_from_sandwich
    (L D : H→L[ℂ] H) (B : ℂ→(H→L[ℂ] H)) (c z : ℂ) {a ε M : ℝ}
    (hε : 0<ε) (ha : 0≤a) (hM : 0≤M)
    (hB : ∀ w ∈ sphere c (a*ε),‖B w‖≤M/ε)
    (hS : ‖z‖*‖D‖*(M/ε)≤1/2)
    (h1 : CircleIntegrable (fun w => sandwichedResolvent L (B w) D z) c (a*ε))
    (h0 : CircleIntegrable (fun w => L*B w*L) c (a*ε)) :
    ‖contourMoment (fun w => sandwichedResolvent L (B w) D z) c (a*ε) 0-
      contourMoment (fun w => L*B w*L) c (a*ε) 0‖ ≤
        (2*a*‖L‖^2*‖D‖*M^2)*(‖z‖/ε) := by
  simp only [contourMoment,pow_zero,one_smul,← smul_sub,← circleIntegral.integral_sub h1 h0]
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (mul_nonneg ha hε.le)
      (f := fun w => sandwichedResolvent L (B w) D z-L*B w*L)
      (c := c) (C := 2*‖L‖^2*‖D‖*(M/ε)^2*‖z‖) (by
        intro w hw
        have hw' := hB w hw
        have hs := (mul_le_mul_of_nonneg_left hw' (show 0≤‖z‖*‖D‖ by positivity)).trans hS
        have ht := sandwiched_resolvent_difference L (B w) D z hs
        refine ht.trans ?_
        gcongr)
  refine h.trans_eq ?_
  field_simp

end CriticalChargeJets
