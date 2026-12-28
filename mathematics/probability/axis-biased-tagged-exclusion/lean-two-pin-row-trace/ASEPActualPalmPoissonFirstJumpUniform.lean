import ASEPActualPalmFiniteArrowPoissonFirstTwo
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmExponentialFirstJumpBound (x:ℝ) (hx:0≤x):
    |Real.exp (-x)-1|≤x ∧ |Real.exp (-x)-1+x|≤x^2:=by
  have hm:Real.exp (-x)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hl:=Real.add_one_le_exp (-x)
  have hu:Real.exp (-x)≤1/(1+x):=by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    calc
      _≤1/(1+x)-1+x:=by linarith
      _=x^2/(1+x):=by field_simp;ring
      _≤x^2:=div_le_self (sq_nonneg _) (by linarith)

theorem actualPalmFiniteArrowPoissonFirstJumpUniform (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let R:=actualPalmFiniteArrowRate p S
    ‖actualPalmFiniteArrowPoisson p S F t η-F η-
      (t:ℂ)*(actualPalmFiniteArrowSum p S F η-(R:ℂ)*F η)‖≤3*M*(R*t)^2:=by
  dsimp only
  let R:=actualPalmFiniteArrowRate p S
  let B:=actualPalmFiniteArrowSum p S F η
  let e:=Real.exp (-(R*t))
  let P:=actualPalmFiniteArrowPoisson p S F t η
  have hR:0≤R:=actualPalmFiniteArrowRateNonneg p hp S
  have hM0:0≤M:=(norm_nonneg _).trans (hM η)
  have hE:=actualPalmExponentialFirstJumpBound (R*t) (mul_nonneg hR ht)
  have htail:‖P-(e:ℂ)*(F η+(t:ℂ)*B)‖≤M*(R*t)^2:=
    actualPalmFiniteArrowPoissonFirstTwo p hp S F M hM t ht η
  have hB:‖B‖≤R*M:=actualPalmFiniteArrowSumBound p hp S F M hM η
  change ‖P-F η-(t:ℂ)*(B-(R:ℂ)*F η)‖≤_
  have he:P-F η-(t:ℂ)*(B-(R:ℂ)*F η)=
      (P-(e:ℂ)*(F η+(t:ℂ)*B))+((e:ℂ)-1+(R:ℂ)*(t:ℂ))*F η+((e:ℂ)-1)*(t:ℂ)*B:=by ring
  rw [he]
  calc
    _≤‖(P-(e:ℂ)*(F η+(t:ℂ)*B))+((e:ℂ)-1+(R:ℂ)*(t:ℂ))*F η‖+‖((e:ℂ)-1)*(t:ℂ)*B‖:=norm_add_le _ _
    _≤‖P-(e:ℂ)*(F η+(t:ℂ)*B)‖+‖((e:ℂ)-1+(R:ℂ)*(t:ℂ))*F η‖+‖((e:ℂ)-1)*(t:ℂ)*B‖:=
      add_le_add_right (norm_add_le _ _) _
    _≤M*(R*t)^2+(R*t)^2*M+(R*t)*t*(R*M):=by
      apply add_le_add
      · apply add_le_add htail
        rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul hE.2 (hM η) (norm_nonneg _) (sq_nonneg _)
      · rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hE.1 ht) hB (norm_nonneg _) (mul_nonneg (mul_nonneg hR ht) ht)
    _=_:=by ring

#print axioms actualPalmExponentialFirstJumpBound
#print axioms actualPalmFiniteArrowPoissonFirstJumpUniform
end
end ASEPTwoPin
