import ASEPActualPalmMarkedCorrectedCylinderBracketFull
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedRealSquareYoung (a b e:ℝ) (he:0<e):
    |a^2-b^2| ≤ e*(a^2+b^2)+e⁻¹*(a-b)^2:=by
  have H:0≤(Real.sqrt e*|a+b|-|a-b|/Real.sqrt e)^2:=sq_nonneg _
  have hs:0<Real.sqrt e:=Real.sqrt_pos.2 he
  have hs2:Real.sqrt e^2=e:=Real.sq_sqrt he.le
  have heq: |a^2-b^2|=|a+b| *|a-b|:=by rw [show a^2-b^2=(a+b)*(a-b) by ring,abs_mul]
  rw [heq]
  have H2:0≤e*(a^2+b^2)+ e⁻¹*(a-b)^2-|a+b| *|a-b|:=by
    have H3:0≤(Real.sqrt e*|a+b|-|a-b|/Real.sqrt e)^2/2:=div_nonneg H (by norm_num)
    have H4:(Real.sqrt e*|a+b|-|a-b|/Real.sqrt e)^2/2=e*(a+b)^2/2+e⁻¹*(a-b)^2/2-|a+b| *|a-b|:=by
      have A: |a+b|^2=(a+b)^2:=sq_abs _
      have B: |a-b|^2=(a-b)^2:=sq_abs _
      calc
        _ = (Real.sqrt e)^2*|a+b|^2/2+|a-b|^2/(Real.sqrt e)^2/2-|a+b| *|a-b| := by field_simp; ring
        _ = _ := by rw [hs2,A,B,div_eq_mul_inv]; ring
    rw [H4] at H3
    have H5:0≤e*(a-b)^2/2:=div_nonneg (mul_nonneg he.le (sq_nonneg _)) (by norm_num)
    have H6:0≤e⁻¹*(a-b)^2/2:=div_nonneg (mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg _)) (by norm_num)
    nlinarith
  linarith

#print axioms actualPalmMarkedRealSquareYoung
end
end ASEPTwoPin
