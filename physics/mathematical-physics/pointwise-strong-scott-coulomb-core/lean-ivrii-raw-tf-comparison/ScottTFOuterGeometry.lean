import ScottHydrogenOuterTail

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 850000

/-- Exact local near-Coulomb potential variation on a physical B4
cell. The scale ratio is precisely (Zℓ)^(-1/2). -/
theorem tf_near_potential_scaled {Z ℓ:ℝ}(hZ:0<Z)(hℓ:0<ℓ)
    (hScale:8*outerScale Z ℓ≤ℓ)(p R:X)(hDist:dist p R=ℓ)
    (a:ℝ)(ha:0≤a)(ha1:a≤1)(x:X)(hx:x∈ball (0:X) 4):
    |(outerScale Z ℓ)^2*(a*Z/dist (p+outerScale Z ℓ • x) R)-a|≤
      8*(Z*ℓ)^(-(1:ℝ)/2):=by
  let s:=outerScale Z ℓ
  have hs:0<s:=Real.sqrt_pos.mpr (div_pos hℓ hZ)
  have hs2:s^2=ℓ/Z:=Real.sq_sqrt (div_nonneg hℓ.le hZ.le)
  let y:=p+s • x
  let d:=dist y R
  have hx4:‖x‖<4:=by simpa [mem_ball,dist_zero_right] using hx
  have hp:dist y p=s*‖x‖:=by
    dsimp [y];rw [dist_eq_norm,show p+s • x-p=s • x by abel,norm_smul,Real.norm_of_nonneg hs.le]
  have hP:dist y p≤4*s:=by rw [hp];nlinarith
  have hD:|d-ℓ|≤4*s:=by
    have H1:=dist_triangle y p R
    have H2:=dist_triangle p y R
    rw [hDist] at H1 H2
    rw [dist_comm p y] at H2
    change |dist y R-ℓ|≤4*s
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hDlo:ℓ/2≤d:=by
    have H := (abs_le.mp hD).1
    change 8*s≤ℓ at hScale
    linarith
  have hd:0<d:=(half_pos hℓ).trans_le hDlo
  have hratio:s/ℓ=(Z*ℓ)^(-(1:ℝ)/2):=by
    dsimp [s,outerScale]
    rw [Real.sqrt_eq_rpow,Real.div_rpow hℓ.le hZ.le,Real.mul_rpow hZ.le hℓ.le]
    rw [show ℓ^((1:ℝ)/2)/Z^((1:ℝ)/2)=ℓ^((1:ℝ)/2)*(Z^((1:ℝ)/2))⁻¹ by rfl,←Real.rpow_neg hZ.le]
    rw [div_eq_mul_inv]
    rw [show ℓ^((1:ℝ)/2)*Z^(-((1:ℝ)/2))*ℓ⁻¹=
      Z^(-((1:ℝ)/2))*(ℓ^((1:ℝ)/2)*ℓ^(-1:ℝ)) by rw [Real.rpow_neg_one];ring,
      ←Real.rpow_add hℓ]
    have E:(1:ℝ)/2+(-1)=-(1/2):=by ring
    rw [E,show -(1:ℝ)/2=-(1/2) by ring]
  change |s^2*(a*Z/d)-a|≤_
  rw [hs2,show ℓ/Z*(a*Z/d)-a=a*(ℓ-d)/d by field_simp [hZ.ne',hd.ne'] <;> ring,
    abs_div,abs_of_nonneg hd.le,abs_mul,abs_of_nonneg ha]
  have H:|ℓ-d|≤4*s:=by rw [abs_sub_comm];exact hD
  have J: a*|ℓ-d|≤4*s:=by exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans H
  rw [←hratio]
  calc
    _≤4*s/d:=div_le_div_of_nonneg_right J hd.le
    _≤4*s/(ℓ/2):=div_le_div_of_nonneg_left (by positivity) (half_pos hℓ) hDlo
    _=_:=by ring

/-- Other nuclear centers are uniformly far away on the physical
cell in the actual separated growing-core range. -/
theorem tf_other_center_distance {M:ℕ}(R:Fin M→X)
    {Z ε:ℝ}(hZ:1≤Z)(hε:0<ε)(hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))
    (m:Fin M)(p:X)(hhi:dist p (R m)≤coreRadius Z ε)
    (hlo:innerRadius Z≤dist p (R m))
    (x:X)(hx:x∈ball (0:X) 4):
    ∀ j,j≠m→Z^(-(1:ℝ)/3)/2≤dist (p+outerScale Z (dist p (R m)) • x) (R j):=by
  let ℓ:=dist p (R m)
  let s:=outerScale Z ℓ
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hs:0<s:=Real.sqrt_pos.mpr (div_pos hℓ hz)
  have h64:64≤Z^((1:ℝ)/3):=hLarge.trans (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num))
  have hCore:coreRadius Z ε≤Z^(-(1:ℝ)/3)/64:=by
    unfold coreRadius
    calc
      _≤Z^(-(2:ℝ)/3):=Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
      _=Z^(-(1:ℝ)/3)*Z^(-(1:ℝ)/3):=by rw [←Real.rpow_add hz];congr 1;ring
      _≤Z^(-(1:ℝ)/3)/64:=by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hz.le _)
        rw [show -(1:ℝ)*3⁻¹= -((1:ℝ)/3) by ring,Real.rpow_neg hz.le]
        exact inv_anti₀ (by norm_num) h64
  have hGeometry:=physical_outer_geometry_from_separation R hz hLarge
    (fun i j hij=> (by nlinarith [Real.rpow_nonneg hz.le (-(1:ℝ)/3)] :2*coreRadius Z ε≤Z^(-(1:ℝ)/3)).trans (hSep i j hij)) m p hhi hlo
  have hScale:8*s≤ℓ:=hGeometry.2
  have hx4:‖x‖<4:=by simpa [mem_ball,dist_zero_right] using hx
  let y:=p+s • x
  have hp:dist y p=s*‖x‖:=by
    dsimp [y];rw [dist_eq_norm,show p+s • x-p=s • x by abel,norm_smul,Real.norm_of_nonneg hs.le]
  have hYP:dist y p≤4*s:=by rw [hp];nlinarith
  have hYm:dist y (R m)≤ℓ+4*s:=by
    have H:=dist_triangle y p (R m)
    change dist y (R m)≤dist y p+ℓ at H
    linarith
  intro j hj
  have hJ:=hSep m j (Ne.symm hj)
  have hT:=dist_triangle (R m) y (R j)
  rw [dist_comm (R m) y] at hT
  change Z^(-(1:ℝ)/3)/2≤dist y (R j)
  linarith

end
end ScottKinetic
#print axioms ScottKinetic.tf_near_potential_scaled
#print axioms ScottKinetic.tf_other_center_distance
