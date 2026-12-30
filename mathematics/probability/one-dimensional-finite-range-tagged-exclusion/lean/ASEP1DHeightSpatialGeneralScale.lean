import ASEP1DActualRankScaleMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
theorem heightSpatialGeneralScaleBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (K:ℤ) (hK:0≤K) (n B:ℕ) (hn:1≤n)
    (dExp aExp:ℕ) (hExp:aExp≤dExp) (hExp2:dExp+1≤2*aExp) (D ε:ℝ) (hD:1≤D) (he:0<ε):
    let x:ℝ:=n
    let d:=D*x^dExp
    let a:=ε*x^aExp
    let l:=a/(2*d)
    ((Finset.Icc (-heightScaleRadius n B) (heightScaleRadius n B)).card:ℝ)^2*
    (1+2*x^24*heightLabVariationRate S p (heightScaleRadius n B) K)*2*Real.exp (d*l^2-l*a)
    ≤ 2*(4*(B:ℝ)+5)^2*(1+2*(∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1)*(4*(B:ℝ)+2*(K:ℝ)+5))*
      x^96*Real.exp (-((ε/D)^2/200)*x) :=by
  dsimp
  let x:ℝ:=n
  let P:=∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1
  have hP:0≤P:=Finset.sum_nonneg fun i _=>hp _
  have hK':0≤(K:ℝ):=by exact_mod_cast hK
  have hx1:1≤x:=by unfold x;exact_mod_cast hn
  have hx:0<x:=by linarith
  have hD0:0<D:=by linarith
  have h1:(1:ℝ)≤(n:ℝ)^48:=by exact one_le_pow₀ hx1
  have hc:=heightScaleRadius_cardBound n B hn
  have hs:=heightScaleVariationRate_bound S p hp K hK n B hn
  have hc2:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hc 2
  have hr:=mul_le_mul_of_nonneg_left hs (show 0≤2*(n:ℝ)^24 by positivity)
  have hR:(1+2*(n:ℝ)^24*heightLabVariationRate S p (heightScaleRadius n B) K)≤
    (1+2*P*(4*(B:ℝ)+2*(K:ℝ)+5))*(n:ℝ)^48:=by
    have H:=add_le_add h1 hr
    convert H using 1 <;> ring
  have hR0:0≤1+2*(n:ℝ)^24*heightLabVariationRate S p (heightScaleRadius n B) K:=by
    have hRate:0≤heightLabVariationRate S p (heightScaleRadius n B) K:=mul_nonneg (Finset.sum_nonneg fun i _=>hp _) (Nat.cast_nonneg _)
    positivity
  have hR1:0≤(1+2*P*(4*(B:ℝ)+2*(K:ℝ)+5))*(n:ℝ)^48:=by positivity
  have H:=mul_le_mul hc2 hR hR0 (sq_nonneg _)
  have hexp: D*x^dExp*(ε*x^aExp/(2*(D*x^dExp)))^2-
      ε*x^aExp/(2*(D*x^dExp))*(ε*x^aExp)≤ -((ε/D)^2/200)*x:=by
    have hden:0<D*x^dExp:=by positivity
    rw [show D*x^dExp*(ε*x^aExp/(2*(D*x^dExp)))^2-
      ε*x^aExp/(2*(D*x^dExp))*(ε*x^aExp)= -(ε^2*x^(2*aExp))/(4*D*x^dExp) by rw [pow_mul];field_simp [hx.ne',hD0.ne'];ring]
    have hPow:x^(dExp+1)≤x^(2*aExp):=pow_le_pow_right₀ hx1 hExp2
    have hA:ε^2*x^(dExp+1)≤ε^2*x^(2*aExp):=mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
    have H1:ε^2*x^(dExp+1)/(4*D*x^dExp)≤ε^2*x^(2*aExp)/(4*D*x^dExp):=div_le_div_of_nonneg_right hA (by positivity)
    rw [pow_succ x dExp] at H1
    rw [show ε^2*(x^dExp*x)/(4*D*x^dExp)=ε^2*x/(4*D) by field_simp [hx.ne',hD0.ne']] at H1
    have H2:(ε/D)^2/200*x≤ε^2*x/(4*D):=by
      rw [div_pow]
      have HH:4*D≤D^2*200:=by nlinarith [mul_nonneg (sub_nonneg.mpr hD) hD0.le]
      have H3:=div_le_div_of_nonneg_left (show 0≤ε^2*x by positivity) (show 0<4*D by positivity) HH
      convert H3 using 1 <;> ring
    simpa [neg_div,neg_mul] using neg_le_neg (H2.trans H1)
  have H2:=mul_le_mul (mul_le_mul_of_nonneg_right H (by norm_num:0≤(2:ℝ))) (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
  dsimp [x,P] at H2
  convert H2 using 1 <;> ring
#print axioms heightSpatialGeneralScaleBound
end
end ASEP1D
