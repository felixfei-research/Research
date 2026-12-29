import ASEPFiniteRangePoissonMomentSummability
import ASEPActualPalmPoissonSecondDifferenceBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 600000

theorem asepFiniteRangeArrowStepIterateContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (hR:0<asepFiniteRangeFiniteArrowRate D p S) (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (n:ℕ) (η:Site→Bool):
    ‖asepFiniteRangeArrowStepIterate D p S F n η‖≤M:=by
  induction n generalizing η with
  | zero=>exact hM η
  | succ n ih=>exact asepFiniteRangeFiniteArrowStepContract D p hp S hR _ M ih η

theorem asepFiniteRangeNormalizedPoissonSecondDifferenceBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (hR:0<asepFiniteRangeFiniteArrowRate D p S) (F:(Site→Bool)→ℂ) (M M2:ℝ)
    (hM:∀η,‖F η‖≤M) (hM2:∀η,‖asepFiniteRangeArrowStepDifference D p S (asepFiniteRangeArrowStepDifference D p S F) η‖≤M2)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let R:=asepFiniteRangeFiniteArrowRate D p S
    ‖asepFiniteRangeFiniteArrowPoisson D p S F t η-F η-((R*t:ℝ):ℂ)*asepFiniteRangeArrowStepDifference D p S F η‖≤M2*(R*t)^2/2:=by
  dsimp only
  let R:=asepFiniteRangeFiniteArrowRate D p S
  let x:=R*t
  let w:=fun n:ℕ=>x^n/(n.factorial:ℝ)
  let U:=asepFiniteRangeArrowStepIterate D p S F
  let J:=asepFiniteRangeArrowStepDifference D p S F η
  let E:=asepFiniteRangeArrowStepTaylorError D p S F
  have hx:0≤x:=mul_nonneg hR.le ht
  have hw:∀n,0≤w n:=fun n=>div_nonneg (pow_nonneg hx _) (by positivity)
  have hs:Summable w:=Real.summable_pow_div_factorial x
  have h1:Summable (fun n:ℕ=>w n*(n:ℝ)):=actualPalmPoissonFirstMomentSummable x
  have h2:Summable (fun n:ℕ=>w n*((n:ℝ)*((n:ℝ)-1)/2)):=actualPalmPoissonSecondMomentSummable x
  have hU:Summable (fun n:ℕ=>(w n:ℂ)*U n η):=by
    apply (hs.mul_right M).of_norm_bounded
    intro n;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_left (asepFiniteRangeArrowStepIterateContract D p hp S hR F M hM n η) (hw n)
  have hF:Summable (fun n:ℕ=>(w n:ℂ)*F η):=(Complex.summable_ofReal.mpr hs).mul_right _
  have hD:Summable (fun n:ℕ=>(w n:ℂ)*(n:ℂ)*J):=by
    exact ((Complex.summable_ofReal.mpr h1).mul_right J).congr (by intro n;push_cast;ring)
  have hE:Summable (fun n:ℕ=>(w n:ℂ)*E n η):=by
    apply ((hU.sub hF).sub hD).congr
    intro n
    unfold E asepFiniteRangeArrowStepTaylorError U J
    ring
  have hsum:(∑'n:ℕ,(w n:ℂ)*E n η)=(∑'n:ℕ,(w n:ℂ)*U n η)-(Real.exp x:ℂ)*F η-((x*Real.exp x:ℝ):ℂ)*J:=by
    have he:∀n:ℕ,(w n:ℂ)*E n η=(w n:ℂ)*U n η-(w n:ℂ)*F η-(w n:ℂ)*(n:ℂ)*J:=by
      intro n;unfold E asepFiniteRangeArrowStepTaylorError U J;ring
    simp_rw [he]
    rw [Summable.tsum_sub (hU.sub hF) hD,Summable.tsum_sub hU hF,tsum_mul_right,tsum_mul_right]
    have hzero:(∑'n:ℕ,(w n:ℂ))=(Real.exp x:ℂ):=by
      rw [←Complex.ofReal_tsum,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    have hone:(∑'n:ℕ,(w n:ℂ)*(n:ℂ))=((x*Real.exp x:ℝ):ℂ):=by
      simp_rw [←Complex.ofReal_natCast,←Complex.ofReal_mul]
      rw [←Complex.ofReal_tsum,actualPalmPoissonFirstMoment]
    rw [hzero,hone]
  have hnorm:Summable (fun n:ℕ=>‖(w n:ℂ)*E n η‖):=summable_norm_iff.mpr hE
  have hb:∀n:ℕ,‖(w n:ℂ)*E n η‖≤(w n*((n:ℝ)*((n:ℝ)-1)/2))*M2:=by
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n),mul_assoc]
    exact mul_le_mul_of_nonneg_left (asepFiniteRangeArrowStepTaylorErrorBound D p hp S hR F M2 hM2 n η) (hw n)
  have H:‖∑'n:ℕ,(w n:ℂ)*E n η‖≤x^2/2*Real.exp x*M2:=by
    calc
      _≤∑'n:ℕ,‖(w n:ℂ)*E n η‖:=norm_tsum_le_tsum_norm hnorm
      _≤∑'n:ℕ,(w n*((n:ℝ)*((n:ℝ)-1)/2))*M2:=Summable.tsum_le_tsum hb hnorm (h2.mul_right M2)
      _=_:=by rw [tsum_mul_right,actualPalmPoissonSecondFactorialMoment]
  have hex:(Real.exp (-x):ℂ)*(Real.exp x:ℂ)=1:=by rw [←Complex.ofReal_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero _),Complex.ofReal_one]
  rw [asepFiniteRangeFiniteArrowPoissonNormalized D p S hR F t η]
  change ‖(Real.exp (-x):ℂ)*(∑'n:ℕ,(w n:ℂ)*U n η)-F η-(x:ℂ)*J‖≤_
  have hEq:(Real.exp (-x):ℂ)*(∑'n:ℕ,(w n:ℂ)*U n η)-F η-(x:ℂ)*J=
      (Real.exp (-x):ℂ)*(∑'n:ℕ,(w n:ℂ)*E n η):=by
    have hh:(Real.exp (-x):ℂ)*(((x*Real.exp x:ℝ):ℂ)*J)=(x:ℂ)*J:=by
      rw [Complex.ofReal_mul]
      calc
        _=(Real.exp (-x):ℂ)*(Real.exp x:ℂ)*(x:ℂ)*J:=by ring
        _=_:=by rw [hex,one_mul]
    rw [hsum,mul_sub,mul_sub,←mul_assoc,hex,one_mul,hh]
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans_eq
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

#print axioms asepFiniteRangeArrowStepIterateContract
#print axioms asepFiniteRangeNormalizedPoissonSecondDifferenceBound
end
end ASEPTwoPin
