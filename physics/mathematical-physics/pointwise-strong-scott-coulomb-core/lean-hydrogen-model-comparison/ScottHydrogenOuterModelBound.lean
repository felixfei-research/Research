import ScottHydrogenModelCellBounds

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 700000

/-- Algebra of the outer nuclear scaling, where t=Zℓ. -/
theorem hydrogen_outer_scale_power {Z ℓ a:ℝ}(hZ:0<Z)(hℓ:0<ℓ)(ha:0≤a):
    (outerScale Z ℓ*(a*Z))^3*(1+a*(Z*ℓ))^(-(3:ℝ)/2)=
      (a^2*(Z*ℓ)/(1+a*(Z*ℓ)))^((3:ℝ)/2):=by
  let t:=Z*ℓ
  have ht:0<t:=mul_pos hZ hℓ
  let s:=outerScale Z ℓ
  have hs:0≤s:=Real.sqrt_nonneg _
  have hs2:s^2=ℓ/Z:=Real.sq_sqrt (div_nonneg hℓ.le hZ.le)
  have hZs:s*Z=Real.sqrt t:=by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,hs2,Real.sq_sqrt ht.le]
    dsimp [t]
    field_simp [hZ.ne']
  change (s*(a*Z))^3*(1+a*t)^(-(3:ℝ)/2)=(a^2*t/(1+a*t))^((3:ℝ)/2)
  rw [show s*(a*Z)=a*(s*Z) by ring,hZs,mul_pow,Real.sqrt_eq_rpow,
    ←Real.rpow_mul_natCast ht.le]
  have hHalf:(1:ℝ)/2*(3:ℕ)=3/2:=by norm_num
  rw [hHalf,show -(3:ℝ)/2= -((3:ℝ)/2) by ring,Real.rpow_neg (by positivity : 0≤1+a*t),
    Real.div_rpow (by positivity : 0≤a^2*t) (by positivity :0≤1+a*t),
    Real.mul_rpow (sq_nonneg _) ht.le,←Real.rpow_natCast_mul ha]
  have hA:(2:ℕ)*(3:ℝ)/2=3:=by norm_num
  rw [show (2:ℕ)*((3:ℝ)/2)=3 by norm_num]
  simp only [Real.rpow_ofNat,div_eq_mul_inv]

/-- Actual pointwise model-center bounds on outer cells from the
classical two-sided hydrogen profile, with no spectral regularity
input beyond that profile. -/
theorem hydrogen_outer_model_center_bounds (d:X→ℝ){q a c C Z:ℝ}
    (hq:0<q)(hqa:q≤a)(ha1:a≤1)(hc:0<c)(hC:0<C)(hZ:0<Z)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2))
    (r:X)(hT:1≤Z*‖r‖):
    2*c*(q^2/2)^((3:ℝ)/2)≤
      2*(outerScale Z ‖r‖*(a*Z))^3*d ((a*Z) • r) ∧
      2*(outerScale Z ‖r‖*(a*Z))^3*d ((a*Z) • r)≤2*C:=by
  have ha:0<a:=hq.trans_le hqa
  have hℓ:0<‖r‖:=by
    by_contra! H
    have hz:=mul_nonpos_of_nonneg_of_nonpos hZ.le H
    linarith
  let t:=Z*‖r‖
  let s:=outerScale Z ‖r‖
  have ht:0<t:=mul_pos hZ hℓ
  have hN:‖(a*Z) • r‖=a*t:=by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg ha.le hZ.le)]
    dsimp [t];ring
  have hAS:0≤s*(a*Z):=mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg ha.le hZ.le)
  have hW:=hydrogen_outer_scale_power hZ hℓ ha.le
  change (s*(a*Z))^3*(1+a*t)^(-(3:ℝ)/2)=(a^2*t/(1+a*t))^((3:ℝ)/2) at hW
  have hL:q^2/2≤a^2*t/(1+a*t):=by
    apply (le_div_iff₀ (by positivity)).mpr
    have hqA:q^2≤a^2:=pow_le_pow_left₀ hq.le hqa _
    have hDen:1+a*t≤2*t:=by nlinarith [mul_le_of_le_one_left ht.le ha1]
    have H:=mul_le_mul_of_nonneg_left hDen (by positivity : q^2/2≥0)
    nlinarith [mul_le_mul_of_nonneg_right hqA ht.le]
  have hU:a^2*t/(1+a*t)≤1:=by
    apply (div_le_iff₀ (by positivity)).mpr
    have hA:a^2≤a:=by nlinarith [mul_le_of_le_one_left ha.le ha1]
    nlinarith [mul_le_mul_of_nonneg_right hA ht.le]
  have hL' :=Real.rpow_le_rpow (show 0≤q^2/2 by positivity) hL (show 0≤(3:ℝ)/2 by norm_num)
  have hU' :=Real.rpow_le_rpow (show 0≤a^2*t/(1+a*t) by positivity) hU (show 0≤(3:ℝ)/2 by norm_num)
  rw [←hW] at hL' hU'
  rw [Real.one_rpow] at hU'
  have H:=hd ((a*Z) • r)
  rw [hN] at H
  have hP:=mul_le_mul_of_nonneg_left H.1 (show 0≤2*(s*(a*Z))^3 by positivity)
  have hQ:=mul_le_mul_of_nonneg_left H.2 (show 0≤2*(s*(a*Z))^3 by positivity)
  constructor
  · change _≤2*(s*(a*Z))^3*d ((a*Z) • r)
    nlinarith [mul_le_mul_of_nonneg_left hL' (show 0≤2*c by positivity)]
  · change 2*(s*(a*Z))^3*d ((a*Z) • r)≤_
    nlinarith [mul_le_mul_of_nonneg_left hU' (show 0≤2*C by positivity)]

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_outer_scale_power
#print axioms ScottKinetic.hydrogen_outer_model_center_bounds
