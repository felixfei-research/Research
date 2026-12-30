import ASEP1DHeightScaleSmoothedBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightScaleSpatialBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (K:ℤ) (hK:0≤K) (n B:ℕ) (hn:1≤n) (ε:ℝ) :
    let x:ℝ:=n
    let δ:=ε*x^12/5
    let d:=x^23+1
    let l:=δ/(2*d)
    ((Finset.Icc (-heightScaleRadius n B) (heightScaleRadius n B)).card:ℝ)^2*
    (1+2*x^24*heightLabVariationRate S p (heightScaleRadius n B) K)*2*Real.exp (d*l^2-l*δ)
    ≤ 2*(4*(B:ℝ)+5)^2*(1+2*(∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1)*(4*(B:ℝ)+2*(K:ℝ)+5))*
      x^96*Real.exp (-(ε^2/200)*x) :=by
  dsimp
  let P:=∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1
  have hP:0≤P:=Finset.sum_nonneg fun i _=>hp _
  have hK':0≤(K:ℝ):=by exact_mod_cast hK
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have h1:(1:ℝ)≤(n:ℝ)^48:=one_le_pow₀ hn1
  have hc:=heightScaleRadius_cardBound n B hn
  have hs:=heightScaleVariationRate_bound S p hp K hK n B hn
  have hc2:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hc 2
  have hr:=mul_le_mul_of_nonneg_left hs (show 0≤2*(n:ℝ)^24 by positivity)
  have hR:(1+2*(n:ℝ)^24*heightLabVariationRate S p (heightScaleRadius n B) K)≤
    (1+2*P*(4*(B:ℝ)+2*(K:ℝ)+5))*(n:ℝ)^48:=by
    change (1+2*(n:ℝ)^24*heightLabVariationRate S p (heightScaleRadius n B) K)≤_
    have H:=add_le_add h1 hr
    convert H using 1 <;> ring
    <;> linarith
  have hR0:0≤1+2*(n:ℝ)^24*heightLabVariationRate S p (heightScaleRadius n B) K:=by
    have hRate:0≤heightLabVariationRate S p (heightScaleRadius n B) K:=mul_nonneg (Finset.sum_nonneg fun i _=>hp _) (Nat.cast_nonneg _)
    positivity
  have hR1:0≤(1+2*P*(4*(B:ℝ)+2*(K:ℝ)+5))*(n:ℝ)^48:=by positivity
  have H:=mul_le_mul hc2 hR hR0 (sq_nonneg _)
  have hexp:=Real.exp_le_exp.mpr (heightScaleExponent n hn ε)
  have H2:=mul_le_mul (mul_le_mul_of_nonneg_right H (by norm_num:0≤(2:ℝ))) hexp (Real.exp_pos _).le (by positivity)
  dsimp [P] at H2
  convert H2 using 1 <;> ring
#print axioms heightScaleSpatialBound
end
end ASEP1D
