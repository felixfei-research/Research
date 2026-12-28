import ASEPActualRPRealScale
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualRPCutoffLowBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C) (n:ℕ) (hn:0<n) (r:ℝ) (hr:C*actualVacancyCutoffDelta γ c n≤r)
    (hr0:0≤r) (hrπ:r<Real.pi) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠n→g B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    ENNReal.ofReal (|(actualRPFormL2 (actualPhysicalBoundedMultiplier n hn p hp hb g hg) g).re|^2)≤
      4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(r/Real.pi))*(n:ℝ≥0∞)^3*
        complexExchangeEnergy n g*complexExchangeEnergy n g:=by
  intro p hp hb
  let F:=fun f hf=>actualPhysicalBoundedMultiplier n hn p hp hb f hf
  let hFg:=actualPhysicalBoundedMultiplierL2 n hn p hp hb g hg
  let L:=actualPhysicalBallProjection n hn r g hg
  let hL:=actualPhysicalBallL2 n hn r g hg
  let hFL:=actualPhysicalBoundedMultiplierL2 n hn p hp hb L hL
  let s:=actualDoubleLogCutoff χ1 χ2 γ 0 R n
  let H:=fun X=>F g hg X-(s:ℂ)*g X
  let hsG:=actualL2_scale (s:ℂ) g hg
  let hsL:=actualL2_scale (s:ℂ) L hL
  have hsc:actualDoubleLogPlateauScalar χ1 χ2 γ R n=(s:ℂ):=by simp [actualDoubleLogPlateauScalar,hn.ne',s]
  have hs:‖(s:ℂ)‖≤1:=by rw [←hsc];exact actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R n
  have he:=actualCutoffMinusPlateauLow χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r hr g hg hcard
  rw [hsc] at he
  change H=(fun X=>F L hL X-(s:ℂ)*L X) at he
  have hdiag:(actualRPFormL2 (F g hg) g).re=(actualRPFormL2 H g).re:=by
    unfold H
    rw [actualRPForm_sub_left _ _ _ hFg hsG hg,actualRPForm_realScale_left,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,actualRPForm_diagonal_re_zero,mul_zero,sub_zero]
  have hvalue:actualRPFormL2 H g=actualRPFormL2 (F L hL) g-(s:ℂ)*actualRPFormL2 L g:=by
    rw [he,actualRPForm_sub_left _ _ _ hFL hsL hg,actualRPForm_realScale_left]
  let K:ℝ≥0∞:=(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(r/Real.pi))*(n:ℝ≥0∞)^3*
        complexExchangeEnergy n g*complexExchangeEnergy n g
  have hFLform:ENNReal.ofReal (‖actualRPFormL2 (F L hL) g‖^2)≤K:=by
    have heq:=actualPhysicalBallBoundedCommutation n hn r p hp hb g hg
    change actualPhysicalBallProjection n hn r (F g hg) hFg=F L hL at heq
    rw [←heq]
    apply (actualLowRPBallOneLeg n hn r hr0 hrπ (F g hg) g hFg hg hcard).trans
    exact mul_le_mul_left' (actualPhysicalBoundedMultiplierEnergy n hn p hp hb g hg) _
  have hLform:ENNReal.ofReal (‖actualRPFormL2 L g‖^2)≤K:=actualLowRPBallOneLeg n hn r hr0 hrπ g g hg hg hcard
  have hsform:‖(s:ℂ)*actualRPFormL2 L g‖≤‖actualRPFormL2 L g‖:=by
    rw [norm_mul];simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg (actualRPFormL2 L g))
  rw [hdiag,hvalue]
  have hh: |(actualRPFormL2 (F L hL) g-(s:ℂ)*actualRPFormL2 L g).re|≤‖actualRPFormL2 (F L hL) g‖+‖actualRPFormL2 L g‖:=
    (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add_left hsform _))
  apply (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hh)).trans
  have ht:(‖actualRPFormL2 (F L hL) g‖+‖actualRPFormL2 L g‖)^2≤2*(‖actualRPFormL2 (F L hL) g‖^2+‖actualRPFormL2 L g‖^2):=by
    nlinarith [sq_nonneg (‖actualRPFormL2 (F L hL) g‖-‖actualRPFormL2 L g‖)]
  apply (ENNReal.ofReal_le_ofReal ht).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply (mul_le_mul_left' (add_le_add hFLform hLform) 2).trans_eq
  unfold K;ring

#print axioms actualRPCutoffLowBound
end
end ASEPTwoPin
