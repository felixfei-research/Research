import ASEP1DHeightOffCharacteristicLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightScaleL2Bound (S:Finset ℤ) (p:ℤ→ℝ) (ρ C:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hC:0≤C) (hp:∀z,0≤p z)
    (n:ℕ) (hn:1≤n) (T:NNReal) (hT:T≤heightScaleHorizon n):
    let x:ℝ:=n
    let M:=heightKernelSecondMoment S p
    let D:=2*((1+ρ)*M+|heightCharacteristic S ρ p|)
    let A:=(S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2
    (9*(ρ*(T:ℝ)*M/(n^18:ℕ)+A*(C*(T:ℝ)*(ρ*(1-ρ))^2*((n^8:ℕ):ℝ)^2/(n^18:ℕ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ (n^18) (n^8))+
          ρ*((T:ℝ)*heightAffineDriftBound S p ρ (n^18))^2)+6*ρ*(1-ρ)*(n^18:ℕ))/x^24
    ≤ (9*(ρ*M+A*(C+5)*(ρ*(1-ρ))^2+ρ*D^2)+6*ρ*(1-ρ))/x^2:=by
  dsimp
  let x:ℝ:=n
  let M:=heightKernelSecondMoment S p
  let D:=2*((1+ρ)*M+|heightCharacteristic S ρ p|)
  let A:=(S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2
  let q:=ρ*(1-ρ)
  have hx1:1≤x:=by unfold x;exact_mod_cast hn
  have hx:0<x:=by linarith
  have hT':(T:ℝ)≤x^24:=by simpa [heightScaleHorizon,x] using NNReal.coe_le_coe.mpr hT
  have hM:0≤M:=Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (sq_nonneg _)
  have hD:0≤D:=by unfold D;positivity
  have hA:0≤A:=by have hs:0≤∑z∈S,(p z*(z:ℝ))^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _;unfold A;positivity
  have hq:0≤q:=mul_nonneg hρ (sub_nonneg.mpr hρ1)
  have hv:=heightBlockAverageVariance_simple ρ (n^18) (n^8) (by positivity) (by positivity)
  push_cast at hv
  have hvar:0≤heightBlockAverageVarianceBound ρ (n^18) (n^8):=by unfold heightBlockAverageVarianceBound;positivity
  have hL1:(T:ℝ)/x^18/x^24≤1/x^2:=by
    calc
      _≤x^24/x^18/x^24:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hT' (by positivity)) (by positivity)
      _=1/x^18:=by field_simp [hx.ne']
      _≤_:=div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hx1 (by decide))
  have hL2:(T:ℝ)*(x^8)^2/x^18/x^24≤1/x^2:=by
    calc
      _≤x^24*(x^8)^2/x^18/x^24:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT' (by positivity)) (by positivity)) (by positivity)
      _=_:=by field_simp [hx.ne'] <;> ring
  have hL3:(T:ℝ)^2*heightBlockAverageVarianceBound ρ (n^18) (n^8)/x^24≤5*q^2/x^2:=by
    have hh:(T:ℝ)^2≤(x^24)^2:=pow_le_pow_left₀ (NNReal.coe_nonneg _) hT' _
    calc
      _≤(x^24)^2*(5*q^2/(x^18*x^8))/x^24:=div_le_div_of_nonneg_right (mul_le_mul hh hv hvar (by positivity)) (by positivity)
      _=_:=by field_simp [hx.ne'] <;> ring
  have hL4:((T:ℝ)*(D/x^18))^2/x^24≤D^2/x^2:=by
    calc
      _≤(x^24*(D/x^18))^2/x^24:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hT' (by positivity)) _) (by positivity)
      _=D^2/x^12:=by field_simp [hx.ne'] <;> ring
      _≤_:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_right₀ hx1 (by decide))
  have hL5:x^18/x^24≤1/x^2:=by
    rw [show x^18/x^24=1/x^6 by field_simp [hx.ne'] <;> ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hx1 (by decide))
  have H1:=mul_le_mul_of_nonneg_left hL1 (show 0≤ρ*M by positivity)
  have H2:=mul_le_mul_of_nonneg_left hL2 (show 0≤C*q^2 by positivity)
  have H3:=mul_le_mul_of_nonneg_left (add_le_add H2 hL3) hA
  have H4:=mul_le_mul_of_nonneg_left hL4 hρ
  have H5:=mul_le_mul_of_nonneg_left hL5 (show 0≤6*q by positivity)
  have H:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add H1 H3) H4) (by norm_num:0≤(9:ℝ))) H5
  unfold heightAffineDriftBound
  push_cast
  dsimp [x,M,D,A,q] at H
  convert H using 1 <;> ring
#print axioms heightScaleL2Bound
end
end ASEP1D
