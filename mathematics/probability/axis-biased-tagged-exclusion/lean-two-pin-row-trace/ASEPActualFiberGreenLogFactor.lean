import ASEPActualFiberFilledMarginal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem log_two_half : (1:ℝ)/2≤Real.log 2:=by
  have h:=Real.log_le_sub_one_of_pos (by norm_num:0<(1:ℝ)/2)
  rw [one_div,Real.log_inv] at h
  linarith

theorem greenLogFactor_ratio (a b:ℝ) (ha:0<a) (hb:0<b):
    greenLogFactor (b^2/a^2)≤4*Real.log (2+a/b):=by
  let x:=a/b
  have hx:0<x:=div_pos ha hb
  have he:(b^2/a^2)⁻¹=x^2:=by dsimp [x];field_simp
  unfold greenLogFactor
  rw [he]
  have hM:max (1:ℝ) (x^2)≤(2+x)^2:=by
    apply max_le
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  have hL:=Real.log_le_log (by positivity:0<max (1:ℝ) (x^2)) hM
  rw [Real.log_pow] at hL
  norm_num at hL
  have hlog:Real.log 2≤Real.log (2+x):=Real.log_le_log (by norm_num) (by linarith)
  have hhalf:=log_two_half
  change 1+Real.log (max 1 (x^2))≤4*Real.log (2+x)
  linarith

#print axioms greenLogFactor_ratio
end
end ASEPTwoPin
