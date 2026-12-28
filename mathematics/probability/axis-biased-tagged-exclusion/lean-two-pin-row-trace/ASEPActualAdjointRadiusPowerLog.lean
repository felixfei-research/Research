import ASEPActualSeparatedHighLowPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem powerLogSmall (α x:ℝ) (hα:0<α) (hx:0<x) (hx1:x≤1):
    x^α*Real.log x⁻¹≤α⁻¹:=by
  have hxp:0<x^α:=Real.rpow_pos_of_pos hx _
  have hxinv:0<x^(-α):=Real.rpow_pos_of_pos hx _
  have hlog:=Real.log_le_sub_one_of_pos hxinv
  rw [Real.log_rpow hx,Real.rpow_neg hx.le,show -α*Real.log x=α*Real.log x⁻¹ by rw [Real.log_inv];ring] at hlog
  have h1:Real.log x⁻¹≥0:=Real.log_nonneg ((one_le_inv₀ hx).2 hx1)
  have h:=mul_le_mul_of_nonneg_left hlog hxp.le
  have he:x^α*((x^α)⁻¹-1)=1-x^α:=by field_simp [hxp.ne']
  rw [he] at h
  rw [←one_div α]
  apply (le_div_iff₀ hα).2
  nlinarith

theorem radiusPowerLogUniform (α n r:ℝ) (hα:0<α) (hn:0≤n) (hr:0<r) (hr8:r≤8):
    r^(2*α)*(Real.log (2+n/r))^2≤(8:ℝ)^(2*α)*(2+8*(α⁻¹)^2)*(Real.log (2+n))^2:=by
  let x:=r/8
  let L:=Real.log (2+n)
  let l:=Real.log x⁻¹
  have hx:0<x:=by unfold x;positivity
  have hx1:x≤1:=(div_le_one₀ (by norm_num:0<(8:ℝ))).2 hr8
  have hL:1/2≤L:=by
    apply log_two_half.trans
    exact Real.log_le_log (by norm_num) (by linarith)
  have hl:0≤l:=Real.log_nonneg ((one_le_inv₀ hx).2 hx1)
  have hbase:Real.log (2+n/r)≤L+l:=by
    unfold L l
    rw [←Real.log_mul (by linarith:2+n≠0) (by positivity:x⁻¹≠0)]
    apply Real.log_le_log (by positivity)
    have he:(2+n)*x⁻¹=2*x⁻¹+8*n/r:=by unfold x;field_simp
    rw [he]
    have hxi:1≤x⁻¹:=(one_le_inv₀ hx).2 hx1
    have hn0:0≤n/r:=by positivity
    rw [show 8*n/r=8*(n/r) by ring]
    linarith
  have hbase0:0≤Real.log (2+n/r):=by
    apply Real.log_nonneg;have h:0≤n/r:=by positivity
    linarith
  have hxs:x^(2*α)=(x^α)^2:=by rw [mul_comm,Real.rpow_mul hx.le,Real.rpow_two]
  have hsmall:x^(2*α)*l^2≤(α⁻¹)^2:=by
    rw [hxs,←mul_pow]
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 (powerLogSmall α x hα hx hx1)
  have hxpow:x^(2*α)≤1:=Real.rpow_le_one hx.le hx1 (by positivity)
  have hsplit:(L+l)^2≤2*L^2+2*l^2:=by nlinarith [sq_nonneg (L-l)]
  have he:r=8*x:=by unfold x;ring
  rw [he,Real.mul_rpow (by norm_num:0≤(8:ℝ)) hx.le]
  -- keep the logarithm in r rather than unfolding it after factorization
  rw [←he]
  calc
    _≤(8:ℝ)^(2*α)*(x^(2*α)*(2*L^2+2*l^2)):=by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((sq_le_sq₀ hbase0 (by linarith)).2 hbase).trans hsplit
    _≤(8:ℝ)^(2*α)*(2*L^2+2*(α⁻¹)^2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hxpL:=mul_le_mul_of_nonneg_right hxpow (sq_nonneg L)
      nlinarith
    _≤_:=by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hL2:(1/4:ℝ)≤L^2:=by nlinarith [sq_nonneg (L-1/2)]
      nlinarith [mul_nonneg (sq_nonneg (α⁻¹)) (show 0≤4*L^2-1 by linarith)]

#print axioms radiusPowerLogUniform
end
end ASEPTwoPin
