import VortexActualProfile

namespace Vortex
noncomputable section

def shiftPoly9 (U : ℝ) : ℝ := (7814560)*U^0+(13472160)*U^1+(272713)*U^2+(-4794515)*U^3+(-2845949)*U^4+(-2014361)*U^5+(828396)*U^6+(688324)*U^7

theorem actual_shift_poly_9_positive (U : ℝ) (hx : 0 ≤ U) : 0 < shiftPoly9 U := by
  by_cases h₁ : U < 1
  · have ha : 0 ≤ U-0 := by linarith
    have hb : 0 < 1-U := by linarith
    have e : (1-0)^7*shiftPoly9 U = 7814560*(U-0)^0*(1-U)^7+68174080*(U-0)^1*(1-U)^6+245211433*(U-0)^2*(1-U)^5+472161050*(U-0)^3*(1-U)^4+523655921*(U-0)^4*(1-U)^3+329595992*(U-0)^5*(1-U)^2+105982212*(U-0)^6*(1-U)^1+13421328*(U-0)^7*(1-U)^0 := by
      unfold shiftPoly9
      ring
    have hp : 0 < 7814560*(U-0)^0*(1-U)^7+68174080*(U-0)^1*(1-U)^6+245211433*(U-0)^2*(1-U)^5+472161050*(U-0)^3*(1-U)^4+523655921*(U-0)^4*(1-U)^3+329595992*(U-0)^5*(1-U)^2+105982212*(U-0)^6*(1-U)^1+13421328*(U-0)^7*(1-U)^0 := by positivity
    have hfac : 0 < (1-0:ℝ)^7 := by norm_num
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) (le_of_not_gt h)
    linarith
  · by_cases h₂ : U < (3/2)
    · have ha : 0 ≤ U-1 := by linarith
      have hb : 0 < (3/2)-U := by linarith
      have e : ((3/2)-1)^7*shiftPoly9 U = 13421328*(U-1)^0*((3/2)-U)^7+87932838*(U-1)^1*((3/2)-U)^6+239636792*(U-1)^2*((3/2)-U)^5+(2795840299/8)*(U-1)^3*((3/2)-U)^4+(2335499839/8)*(U-1)^4*((3/2)-U)^3+(4438385327/32)*(U-1)^5*((3/2)-U)^2+(560940703/16)*(U-1)^6*((3/2)-U)^1+(7894709/2)*(U-1)^7*((3/2)-U)^0 := by
        unfold shiftPoly9
        ring
      have hp : 0 < 13421328*(U-1)^0*((3/2)-U)^7+87932838*(U-1)^1*((3/2)-U)^6+239636792*(U-1)^2*((3/2)-U)^5+(2795840299/8)*(U-1)^3*((3/2)-U)^4+(2335499839/8)*(U-1)^4*((3/2)-U)^3+(4438385327/32)*(U-1)^5*((3/2)-U)^2+(560940703/16)*(U-1)^6*((3/2)-U)^1+(7894709/2)*(U-1)^7*((3/2)-U)^0 := by positivity
      have hfac : 0 < ((3/2)-1:ℝ)^7 := by norm_num
      by_contra h
      have hn := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) (le_of_not_gt h)
      linarith
    · by_cases h₃ : U < 2
      · have ha : 0 ≤ U-(3/2) := by linarith
        have hb : 0 < 2-U := by linarith
        have e : (2-(3/2))^7*shiftPoly9 U = (7894709/2)*(U-(3/2))^0*(2-U)^7+(323266705/16)*(U-(3/2))^1*(2-U)^6+(1586297351/32)*(U-(3/2))^2*(2-U)^5+(1548632937/16)*(U-(3/2))^3*(2-U)^4+(1304586777/8)*(U-(3/2))^4*(2-U)^3+(740875647/4)*(U-(3/2))^5*(2-U)^2+114236460*(U-(3/2))^6*(2-U)^1+28621692*(U-(3/2))^7*(2-U)^0 := by
          unfold shiftPoly9
          ring
        have hp : 0 < (7894709/2)*(U-(3/2))^0*(2-U)^7+(323266705/16)*(U-(3/2))^1*(2-U)^6+(1586297351/32)*(U-(3/2))^2*(2-U)^5+(1548632937/16)*(U-(3/2))^3*(2-U)^4+(1304586777/8)*(U-(3/2))^4*(2-U)^3+(740875647/4)*(U-(3/2))^5*(2-U)^2+114236460*(U-(3/2))^6*(2-U)^1+28621692*(U-(3/2))^7*(2-U)^0 := by positivity
        have hfac : 0 < (2-(3/2):ℝ)^7 := by norm_num
        by_contra h
        have hn := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) (le_of_not_gt h)
        linarith
      · have hw : 0 ≤ U-2 := by linarith
        have e : shiftPoly9 U = 28621692*(U-2)^0+172230768*(U-2)^1+403422735*(U-2)^2+409868253*(U-2)^3+219444921*(U-2)^4+65745607*(U-2)^5+10464932*(U-2)^6+688324*(U-2)^7 := by unfold shiftPoly9; ring
        rw [e]
        positivity

def shiftPoly10 (U : ℝ) : ℝ := (682276)*U^0+(943292)*U^1+(-8869)*U^2+(-219707)*U^3+(-106967)*U^4+(-73865)*U^5+(44590)*U^6+(25350)*U^7

theorem actual_shift_poly_10_positive (U : ℝ) (hx : 0 ≤ U) : 0 < shiftPoly10 U := by
  by_cases h₁ : U < 2
  · have ha : 0 ≤ U-0 := by linarith
    have hb : 0 < 2-U := by linarith
    have e : (2-0)^7*shiftPoly10 U = 682276*(U-0)^0*(2-U)^7+6662516*(U-0)^1*(2-U)^6+25611824*(U-0)^2*(2-U)^5+50243384*(U-0)^3*(2-U)^4+52514484*(U-0)^4*(2-U)^3+24227764*(U-0)^5*(2-U)^2+1879416*(U-0)^6*(2-U)^1+2799136*(U-0)^7*(2-U)^0 := by
      unfold shiftPoly10
      ring
    have hp : 0 < 682276*(U-0)^0*(2-U)^7+6662516*(U-0)^1*(2-U)^6+25611824*(U-0)^2*(2-U)^5+50243384*(U-0)^3*(2-U)^4+52514484*(U-0)^4*(2-U)^3+24227764*(U-0)^5*(2-U)^2+1879416*(U-0)^6*(2-U)^1+2799136*(U-0)^7*(2-U)^0 := by positivity
    have hfac : 0 < (2-0:ℝ)^7 := by norm_num
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) (le_of_not_gt h)
    linarith
  · have hw : 0 ≤ U-2 := by linarith
    have e : shiftPoly10 U = 2799136*(U-2)^0+8857268*(U-2)^1+17933281*(U-2)^2+17300357*(U-2)^3+8927783*(U-2)^4+2590615*(U-2)^5+399490*(U-2)^6+25350*(U-2)^7 := by unfold shiftPoly10; ring
    rw [e]
    positivity

def shiftS (d U : ℝ) : ℝ := 1+d*(U-1)
def shiftH (d A U : ℝ) : ℝ := U^3+U^2+U+1+A*shiftS d U
def shiftHp (d A U : ℝ) : ℝ := 3*U^2+2*U+1+A*d
def shiftHpp (U : ℝ) : ℝ := 6*U+2
def shiftLogDeriv (d A U : ℝ) : ℝ :=
  2/U-d/(2*shiftS d U)-shiftHp d A U/(2*shiftH d A U)
def shiftLogDerivPrime (d A U : ℝ) : ℝ :=
  -2/U^2+d^2/(2*(shiftS d U)^2)-
  (shiftHpp U*shiftH d A U-(shiftHp d A U)^2)/(2*(shiftH d A U)^2)
def shiftResidual (n d A U : ℝ) : ℝ :=
  4*(shiftS d U*(shiftLogDerivPrime d A U+(shiftLogDeriv d A U)^2)+d*shiftLogDeriv d A U)/(n^2*d^3)
  +(A*shiftS d U*(U-1)-1)/(shiftS d U*shiftH d A U)

set_option maxHeartbeats 1000000 in
theorem actual_shift_residual_9 (U : ℝ) (hU : 0 < U) :
    444528 * (U^2 * shiftS (7/20) U * (shiftH (7/20) 5 U)^2) *
      shiftResidual 9 (7/20) 5 U = shiftPoly9 U := by
  have hs : 0 < shiftS (7/20) U := by unfold shiftS; linarith
  have hh : 0 < shiftH (7/20) 5 U := by unfold shiftH; positivity
  unfold shiftResidual shiftLogDerivPrime shiftLogDeriv
  field_simp [ne_of_gt hU, ne_of_gt hs, ne_of_gt hh]
  simp only [shiftPoly9, shiftH, shiftHp, shiftHpp, shiftS]
  ring

set_option maxHeartbeats 1000000 in
theorem actual_shift_residual_10 (U : ℝ) (hU : 0 < U) :
    13500 * (U^2 * shiftS (3/10) U * (shiftH (3/10) 7 U)^2) *
      shiftResidual 10 (3/10) 7 U = shiftPoly10 U := by
  have hs : 0 < shiftS (3/10) U := by unfold shiftS; linarith
  have hh : 0 < shiftH (3/10) 7 U := by unfold shiftH; positivity
  unfold shiftResidual shiftLogDerivPrime shiftLogDeriv
  field_simp [ne_of_gt hU, ne_of_gt hs, ne_of_gt hh]
  simp only [shiftPoly10, shiftH, shiftHp, shiftHpp, shiftS]
  ring

theorem actual_shift_residuals_positive (U : ℝ) (hU : 0 < U) :
    0 < shiftResidual 9 (7/20) 5 U ∧ 0 < shiftResidual 10 (3/10) 7 U := by
  constructor
  · have hs : 0 < shiftS (7/20) U := by unfold shiftS; linarith
    have hh : 0 < shiftH (7/20) 5 U := by unfold shiftH; positivity
    have hp := actual_shift_poly_9_positive U hU.le
    have heq := actual_shift_residual_9 U hU
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 444528 * (U^2*shiftS (7/20) U*(shiftH (7/20) 5 U)^2)) (le_of_not_gt h)
    linarith
  · have hs : 0 < shiftS (3/10) U := by unfold shiftS; linarith
    have hh : 0 < shiftH (3/10) 7 U := by unfold shiftH; positivity
    have hp := actual_shift_poly_10_positive U hU.le
    have heq := actual_shift_residual_10 U hU
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 13500 * (U^2*shiftS (3/10) U*(shiftH (3/10) 7 U)^2)) (le_of_not_gt h)
    linarith

#print axioms Vortex.actual_shift_poly_9_positive
#print axioms Vortex.actual_shift_poly_10_positive
#print axioms Vortex.actual_shift_residual_9
#print axioms Vortex.actual_shift_residual_10
#print axioms Vortex.actual_shift_residuals_positive
end
end Vortex
