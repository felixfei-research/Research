import ASEP1DHeightScalingGeometry
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightBlockAverageVariance_simple (ρ:ℝ) (N ell:ℕ) (hN:0<N) (hell:0<ell):
    heightBlockAverageVarianceBound ρ N ell≤5*(ρ*(1-ρ))^2/((N:ℝ)*(ell:ℝ)):=by
  unfold heightBlockAverageVarianceBound
  have hn:(0:ℝ)<N:=by exact_mod_cast hN
  have he:(1:ℝ)≤ell:=by exact_mod_cast hell
  have he0:(0:ℝ)<ell:=by linarith
  have h1: 2*(ρ*(1-ρ))^2/((2*(ell:ℝ)+1)*(2*(ell:ℝ)))*(4*(ell:ℝ)+1)≤5*(ρ*(1-ρ))^2/(ell:ℝ):=by
    have hden:0<((2*(ell:ℝ)+1)*(2*(ell:ℝ))):=by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hden he0).mpr
    have h:(2:ℝ)*(4*(ell:ℝ)+1)*(ell:ℝ)≤5*((2*(ell:ℝ)+1)*(2*(ell:ℝ))):=by nlinarith [sq_nonneg ((ell:ℝ))]
    have H:=mul_le_mul_of_nonneg_left h (sq_nonneg (ρ*(1-ρ)))
    convert H using 1 <;> ring
  have H:=div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) N)
  convert H using 1 <;> ring
theorem heightScaleRadius_cardBound (n B:ℕ) (hn:1≤n):
    ((Finset.Icc (-heightScaleRadius n B) (heightScaleRadius n B)).card:ℝ)≤(4*(B:ℝ)+5)*(n:ℝ)^24:=by
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have h1:(1:ℝ)≤(n:ℝ)^24:=one_le_pow₀ hn1
  have hr:0≤heightScaleRadius n B:=by unfold heightScaleRadius;positivity
  rw [Int.card_Icc,show ((heightScaleRadius n B+1-(-heightScaleRadius n B)).toNat:ℝ)=((heightScaleRadius n B+1-(-heightScaleRadius n B):ℤ):ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega:0≤heightScaleRadius n B+1-(-heightScaleRadius n B))]
  unfold heightScaleRadius
  push_cast
  linarith
theorem heightScaleVariationRate_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (K:ℤ) (hK:0≤K) (n B:ℕ) (hn:1≤n):
    heightLabVariationRate S p (heightScaleRadius n B) K≤
      (∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1)*(4*(B:ℝ)+2*(K:ℝ)+5)*(n:ℝ)^24:=by
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have h1:(1:ℝ)≤(n:ℝ)^24:=one_le_pow₀ hn1
  have hr:0≤heightScaleRadius n B:=by unfold heightScaleRadius;positivity
  have hk:0≤(K:ℝ):=by exact_mod_cast hK
  unfold heightLabVariationRate
  have hc:((Finset.Icc (-(heightScaleRadius n B+K)) (heightScaleRadius n B+K)).card:ℝ)≤(4*(B:ℝ)+2*(K:ℝ)+5)*(n:ℝ)^24:=by
    rw [Int.card_Icc]
    have he:0≤heightScaleRadius n B+K+1-(-(heightScaleRadius n B+K)):=by omega
    rw [show (((heightScaleRadius n B+K+1-(-(heightScaleRadius n B+K))).toNat:ℕ):ℝ)=((heightScaleRadius n B+K+1-(-(heightScaleRadius n B+K)):ℤ):ℝ) by exact_mod_cast Int.toNat_of_nonneg he]
    unfold heightScaleRadius
    push_cast
    nlinarith [mul_nonneg hk (sub_nonneg.mpr h1)]
  have hs:0≤∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1:=Finset.sum_nonneg (fun i _=>hp i.val.1)
  have H:=mul_le_mul_of_nonneg_left hc hs
  convert H using 1 <;> ring
#print axioms heightBlockAverageVariance_simple
#print axioms heightScaleRadius_cardBound
#print axioms heightScaleVariationRate_bound
end
end ASEP1D
