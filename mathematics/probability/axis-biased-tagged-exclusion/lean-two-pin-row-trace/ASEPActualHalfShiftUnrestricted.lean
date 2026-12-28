import ASEPActualPinHalfShiftIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPhysicalRadius_le_eight (p:UnitTorus2):physicalMomentumRadius p≤8:=by
  unfold physicalMomentumRadius
  apply (Real.sqrt_le_iff).2 ⟨by norm_num,?_⟩
  have h1:|actualPrincipalCoord (p 0)|≤4:=(actualPrincipalCoord_abs _).trans Real.pi_le_four
  have h2:|actualPrincipalCoord (p 1)|≤4:=(actualPrincipalCoord_abs _).trans Real.pi_le_four
  have h1s:actualPrincipalCoord (p 0)^2≤4^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 h1
  have h2s:actualPrincipalCoord (p 1)^2≤4^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 h2
  linarith

theorem actualUnrestrictedHalfShiftScalar (m n:ℕ) (hn:0<n) (hm:m≤n) (z:FreeTupleTorus m) (j:Fin 2):
    ENNReal.ofReal (parentHalfShift j z)*
      (∫⁻ q:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q)))≤
      ENNReal.ofReal (33280*(Real.log (2+(n:ℝ)))^2):=by
  let p:=freeTotalMomentum z
  let R:=physicalMomentumRadius p
  let lam:=freeTupleSymbol z
  have hgap:=actualParentFreeSymbolGap m n hn hm z
  have hS:=actualHalfShift_axis_le p j
  have hR0:0≤R:=Real.sqrt_nonneg _
  by_cases hzero:R=0
  · have hS0:parentHalfShift j z=0:=by
      apply le_antisymm _ (abs_nonneg _)
      change |Real.sin (actualPrincipalCoord (p j)/2)|≤0
      exact hS.trans (by change R/2≤0;rw [hzero,zero_div])
    rw [hS0,ENNReal.ofReal_zero,zero_mul];exact zero_le _
  · have hR:0<R:=lt_of_le_of_ne hR0 (Ne.symm hzero)
    have hlam:0<lam:=(div_pos (sq_pos_of_pos hR) (by positivity:0<4*(n:ℝ))).trans_le hgap
    have hbound:(n:ℝ)/lam≤4*(n:ℝ)^2/R^2:=by
      have hh:(n:ℝ)/lam≤(n:ℝ)/(R^2/(4*(n:ℝ))):=by gcongr
      have he:(n:ℝ)/(R^2/(4*(n:ℝ)))=4*(n:ℝ)^2/R^2:=by field_simp
      rwa [he] at hh
    have hlog:Real.log (2+(n:ℝ)/lam)≤Real.log (2+4*(n:ℝ)^2/R^2):=Real.log_le_log (by positivity) (by linarith)
    have hlog0:0≤Real.log (2+(n:ℝ)/lam):=by
      apply Real.log_nonneg
      have hn':0≤(n:ℝ)/lam:=by positivity
      linarith
    have hslog: (Real.log (2+(n:ℝ)/lam))^2≤(Real.log (2+4*(n:ℝ)^2/R^2))^2:=(sq_le_sq₀ hlog0 (hlog0.trans hlog)).2 hlog
    have hsc:=scaledLogSquare (4*(n:ℝ)^2) 8 R (by positivity) (by norm_num) hR (actualPhysicalRadius_le_eight p)
    have hbase:Real.log (2+4*(n:ℝ)^2/8^2)≤2*Real.log (2+(n:ℝ)):=by
      rw [show 2*Real.log (2+(n:ℝ))=Real.log ((2+(n:ℝ))^2) by rw [Real.log_pow];norm_num]
      apply Real.log_le_log (by positivity)
      norm_num
      nlinarith [sq_nonneg (n:ℝ),show 0≤(n:ℝ) by positivity]
    have hbase0:0≤Real.log (2+4*(n:ℝ)^2/8^2):=by
      apply Real.log_nonneg
      have h:0≤4*(n:ℝ)^2/8^2:=by positivity
      linarith
    have hbsq:(Real.log (2+4*(n:ℝ)^2/8^2))^2≤(2*Real.log (2+(n:ℝ)))^2:=(sq_le_sq₀ hbase0 (hbase0.trans hbase)).2 hbase
    have hglobal:=actualShiftedLogGreen n hn lam hlam p
    apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hS) hglobal)
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1:=mul_le_mul_of_nonneg_left hslog hR0
    have h2:=mul_le_mul_of_nonneg_left hbsq (by norm_num:0≤(130:ℝ)*8)
    have h3:=h1.trans (hsc.trans h2)
    change R/2*(16*(Real.log (2+(n:ℝ)/lam))^2)≤_
    linarith

#print axioms actualUnrestrictedHalfShiftScalar
end
end ASEPTwoPin
