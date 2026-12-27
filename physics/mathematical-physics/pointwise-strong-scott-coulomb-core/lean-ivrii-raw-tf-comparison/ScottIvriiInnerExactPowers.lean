import ScottPhysicalScottWithHydrogen

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
set_option maxHeartbeats 700000

/-- Precisely the two raw terms of the pinned Ivrii 1908.05478v6
Theorem 1.3 (1.13)-(1.14). No claim to prove that external theorem. -/
def ivriiF (Z a κ δ:ℝ):ℝ:=(Z^((13:ℝ)/6-δ)*a^(-(1:ℝ)/2)+Z^4*a^3)*Z^κ
def ivriiG (Z a κ δ:ℝ):ℝ:=(Z^((7:ℝ)/6-δ)*a^((3:ℝ)/2)+Z^2*a^3)*Z^κ

theorem positive_power_rescale {Z b:ℝ}(hZ:0<Z)(hb:0<b)(p q r:ℝ):
    Z^p*(b/Z)^q*Z^r = Z^(p-q+r)*b^q:=by
  rw [Real.div_rpow hb.le hZ.le,div_eq_mul_inv,←Real.rpow_neg hZ.le]
  calc
    _=(Z^p*Z^(-q)*Z^r)*b^q:=by ring
    _=_:=by rw [←Real.rpow_add hZ,←Real.rpow_add hZ,sub_eq_add_neg]

/-- Exact inner F expression with the cell-volume Z^-3 factor. -/
theorem ivrii_inner_F_scaled {Z b:ℝ}(hZ:0<Z)(hb:0<b)(κ δ:ℝ):
    ivriiF Z (b/Z) κ δ*Z^(-(3:ℝ))=
      Z^(-(1:ℝ)/3-δ+κ)*b^(-(1:ℝ)/2)+Z^(-2+κ)*b^(3:ℝ):=by
  unfold ivriiF
  rw [add_mul,add_mul]
  have h1:Z^((13:ℝ)/6-δ)*(b/Z)^(-(1:ℝ)/2)*Z^κ*Z^(-(3:ℝ))=
    Z^((13:ℝ)/6-δ)*(b/Z)^(-(1:ℝ)/2)*Z^(κ-3):=by
    rw [mul_assoc,←Real.rpow_add hZ,show κ-3=κ+ -3 by ring]
  have h2:Z^4*(b/Z)^3*Z^κ*Z^(-(3:ℝ))=
    Z^(4:ℝ)*(b/Z)^(3:ℝ)*Z^(κ-3):=by
    rw [mul_assoc,←Real.rpow_add hZ,Real.rpow_ofNat,Real.rpow_ofNat,sub_eq_add_neg]
  rw [h1,h2,positive_power_rescale hZ hb,positive_power_rescale hZ hb]
  congr 1 <;> congr 1 <;> ring

theorem ivrii_inner_G_scaled {Z b:ℝ}(hZ:0<Z)(hb:0<b)(κ δ:ℝ):
    ivriiG Z (b/Z) κ δ=
      Z^(-(1:ℝ)/3-δ+κ)*b^((3:ℝ)/2)+Z^(-1+κ)*b^(3:ℝ):=by
  unfold ivriiG
  rw [add_mul]
  have h2:Z^2*(b/Z)^3*Z^κ=Z^(2:ℝ)*(b/Z)^(3:ℝ)*Z^κ:=by rw [Real.rpow_ofNat,Real.rpow_ofNat]
  rw [h2,positive_power_rescale hZ hb,positive_power_rescale hZ hb]
  congr 1 <;> congr 1 <;> ring

theorem ivrii_sqrt_add_bound {x y:ℝ}(hx:0≤x)(hy:0≤y):
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y:=by
  have h:Real.sqrt (x+y)^2≤(Real.sqrt x+Real.sqrt y)^2:=by
    rw [Real.sq_sqrt (add_nonneg hx hy)]
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)) h

theorem ivrii_inner_sqrt_bound {Z b:ℝ}(hZ:0<Z)(hb:0<b)(κ δ:ℝ):
    Real.sqrt (ivriiF Z (b/Z) κ δ*Z^(-(3:ℝ)))≤
      Z^(-(1:ℝ)/6-δ/2+κ/2)*b^(-(1:ℝ)/4)+Z^(-1+κ/2)*b^((3:ℝ)/2):=by
  rw [ivrii_inner_F_scaled hZ hb]
  calc
    _≤Real.sqrt (Z^(-(1:ℝ)/3-δ+κ)*b^(-(1:ℝ)/2))+
       Real.sqrt (Z^(-2+κ)*b^(3:ℝ)):=ivrii_sqrt_add_bound (by positivity) (by positivity)
    _=_:=by
      rw [Real.sqrt_mul (Real.rpow_nonneg hZ.le _),Real.sqrt_mul (Real.rpow_nonneg hZ.le _)]
      simp_rw [Real.sqrt_eq_rpow,←Real.rpow_mul hZ.le,←Real.rpow_mul hb.le]
      congr 1 <;> congr 1 <;> ring

/-- Actual raw inner bound after radius a=(L+4)/Z and local volume
Z^-3 have been substituted into the original F and G. -/
theorem ivrii_inner_raw_power_budget {Z L:ℝ}(hZ:0<Z)(hL:1≤L)(κ δ:ℝ):
    Real.sqrt (ivriiF Z ((L+4)/Z) κ δ*Z^(-(3:ℝ)))+ivriiG Z ((L+4)/Z) κ δ≤
      125*innerRawError Z L κ δ:=by
  let b:=L+4
  have hLp:0<L:=zero_lt_one.trans_le hL
  have hb:0<b:=by dsimp [b];positivity
  have hB1:L≤b:=by dsimp [b];linarith
  have hB5:b≤5*L:=by dsimp [b];linarith
  have hNeg:b^(-(1:ℝ)/4)≤L^(-(1:ℝ)/4):=
    Real.rpow_le_rpow_of_exponent_nonpos hLp hB1 (by norm_num)
  have hPos {q:ℝ}(hq:0≤q)(hq3:q≤3):b^q≤125*L^q:=by
    have h:=Real.rpow_le_rpow hb.le hB5 hq
    rw [Real.mul_rpow (by norm_num:0≤(5:ℝ)) hLp.le] at h
    have h5:(5:ℝ)^q≤125:=by
      have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(5:ℝ)) hq3
      norm_num [Real.rpow_ofNat] at H
      exact H
    exact h.trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hLp.le _))
  have hS:=ivrii_inner_sqrt_bound hZ hb κ δ
  have hG:=ivrii_inner_G_scaled hZ hb κ δ
  change Real.sqrt (ivriiF Z (b/Z) κ δ*Z^(-(3:ℝ)))+ivriiG Z (b/Z) κ δ≤_
  rw [hG]
  have h1:=mul_le_mul_of_nonneg_left hNeg (Real.rpow_nonneg hZ.le (-(1:ℝ)/6-δ/2+κ/2))
  have h2:=mul_le_mul_of_nonneg_left (hPos (q:=(3:ℝ)/2) (by norm_num) (by norm_num)) (Real.rpow_nonneg hZ.le (-1+κ/2))
  have h3:=mul_le_mul_of_nonneg_left (hPos (q:=(3:ℝ)/2) (by norm_num) (by norm_num)) (Real.rpow_nonneg hZ.le (-(1:ℝ)/3-δ+κ))
  have h4:=mul_le_mul_of_nonneg_left (hPos (q:=3) (by norm_num) (by norm_num)) (Real.rpow_nonneg hZ.le (-1+κ))
  unfold innerRawError
  nlinarith [hS,h1,h2,h3,h4,show 0≤Z^(-(1:ℝ)/6-δ/2+κ/2)*L^(-(1:ℝ)/4) by positivity]

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_inner_F_scaled
#print axioms ScottKinetic.ivrii_inner_G_scaled
#print axioms ScottKinetic.ivrii_inner_sqrt_bound
#print axioms ScottKinetic.ivrii_inner_raw_power_budget
