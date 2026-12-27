import ScottIvriiOuterRawAdapter

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 850000

/-- Classical spinless Coulomb spectral-density tail, in the
normalization -Δ-1/r. The input is the actual tail estimate,
not the desired normalized TF cell comparison. -/
structure HydrogenTailInput (d:X→ℝ)(C R:ℝ):Prop where
  tail:∀ x, R≤‖x‖→
    |d x-(1/(6*Real.pi^2))*‖x‖^(-(3:ℝ)/2)|≤C*‖x‖^(-(5:ℝ)/2)

theorem hydrogen_outer_tail_scale_exact {Z ℓ a:ℝ}
    (hZ:0<Z)(hℓ:0<ℓ)(ha:0<a):
    (outerScale Z ℓ*(a*Z))^3*(a*(Z*ℓ))^(-(3:ℝ)/2)=a^((3:ℝ)/2) :=by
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
  change (s*(a*Z))^3*(a*t)^(-(3:ℝ)/2)=a^((3:ℝ)/2)
  rw [show s*(a*Z)=a*(s*Z) by ring,hZs,mul_pow,Real.sqrt_eq_rpow,
    ←Real.rpow_mul_natCast ht.le,Real.mul_rpow ha.le ht.le]
  have hHalf:(1:ℝ)/2*(3:ℕ)=3/2:=by norm_num
  rw [hHalf]
  calc
    _=(a^(3:ℝ)*a^(-(3:ℝ)/2))*(t^((3:ℝ)/2)*t^(-(3:ℝ)/2)):=by
      rw [show (a^(3:ℝ))=a^(3:ℕ) by norm_num]
      ring
    _=_:=by
      rw [←Real.rpow_add ha,←Real.rpow_add ht,
        show (3:ℝ)+(-(3:ℝ)/2)=3/2 by ring,
        show (3:ℝ)/2+(-(3:ℝ)/2)=0 by ring,Real.rpow_zero,mul_one]

/-- Exact normalization of the external hydrogenic tail gives a
center estimate on the outer cell, with coefficient spin two. -/
theorem hydrogen_outer_tail_center
    (d:X→ℝ){C R Z a:ℝ}(hC:0≤C)(hZ:0<Z)(ha:0<a)
    (tail:HydrogenTailInput d C R)(r:X)(hℓ:0<‖r‖)
    (hR:R≤a*(Z*‖r‖)):
    |2*(outerScale Z ‖r‖*(a*Z))^3*d ((a*Z) • r)
      -(2/(6*Real.pi^2))*a^((3:ℝ)/2)|≤
      2*C*a^((1:ℝ)/2)*(Z*‖r‖)^(-1:ℝ):=by
  let t:=Z*‖r‖
  let K:=(outerScale Z ‖r‖*(a*Z))^3
  have ht:0<t:=mul_pos hZ hℓ
  have hK:0≤K:=by dsimp [K,outerScale];positivity
  have hN:‖(a*Z) • r‖=a*t:=by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg ha.le hZ.le)]
    dsimp [t];ring
  have H:=tail.tail ((a*Z) • r) (by rw [hN];exact hR)
  rw [hN] at H
  have E:K*(a*t)^(-(3:ℝ)/2)=a^((3:ℝ)/2):=hydrogen_outer_tail_scale_exact hZ hℓ ha
  have E2:K*(a*t)^(-(5:ℝ)/2)=a^((1:ℝ)/2)*t^(-1:ℝ):=by
    rw [show -(5:ℝ)/2=-(3:ℝ)/2+(-1) by ring,Real.rpow_add (mul_pos ha ht)]
    calc
      _=(K*(a*t)^(-(3:ℝ)/2))*(a*t)^(-1:ℝ):=by ring
      _=_:=by
        rw [E,Real.mul_rpow ha.le ht.le]
        rw [show a^((3:ℝ)/2)*(a^(-1:ℝ)*t^(-1:ℝ))=(a^((3:ℝ)/2)*a^(-1:ℝ))*t^(-1:ℝ) by ring,
          ←Real.rpow_add ha]
        congr 1
        congr 1
        ring
  change |2*K*d ((a*Z) • r)-(2/(6*Real.pi^2))*a^((3:ℝ)/2)|≤_
  rw [←E,show 2*K*d ((a*Z) • r)-(2/(6*Real.pi^2))*(K*(a*t)^(-(3:ℝ)/2))=
      (2*K)*(d ((a*Z) • r)-(1/(6*Real.pi^2))*(a*t)^(-(3:ℝ)/2)) by ring,
      abs_mul,abs_of_nonneg (by positivity:0≤2*K)]
  calc
    _≤2*K*(C*(a*t)^(-(5:ℝ)/2)):=mul_le_mul_of_nonneg_left H (by positivity)
    _=2*C*(K*(a*t)^(-(5:ℝ)/2)):=by ring
    _=_:=by rw [E2];ring

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_outer_tail_scale_exact
#print axioms ScottKinetic.hydrogen_outer_tail_center
