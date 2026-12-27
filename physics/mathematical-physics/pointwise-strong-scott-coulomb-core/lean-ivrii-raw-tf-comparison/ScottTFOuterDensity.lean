import ScottTFOuterPotential

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 900000

def tfWeylCoeff:ℝ:=2/(6*Real.pi^2)

def tfWeylDensity (u:ℝ):ℝ:=tfWeylCoeff*(max 0 u)^((3:ℝ)/2)

theorem tf_weyl_coeff_pos:0<tfWeylCoeff:=by unfold tfWeylCoeff;positivity

/-- Elementary uniform Lipschitz estimate for the actual Weyl
density power with positive part, valid across the zero threshold. -/
theorem tf_weyl_power_lipschitz {u a K:ℝ}(ha:0≤a)(haK:a≤K)(huK:u≤K):
    |(max 0 u)^((3:ℝ)/2)-a^((3:ℝ)/2)|≤2*Real.sqrt K*|u-a|:=by
  let v:=max 0 u
  have hv:0≤v:=le_max_left _ _
  have hK:0≤K:=ha.trans haK
  have hvK:v≤K:=max_le hK huK
  have hAbs:|v-a|≤|u-a|:=by
    by_cases hu:0≤u
    · simp [v,max_eq_right hu]
    · have hu':u≤0:=le_of_not_ge hu
      dsimp [v]
      rw [max_eq_left hu',zero_sub,abs_neg,abs_of_nonneg ha,abs_of_nonpos (by linarith:u-a≤0)]
      linarith
  let P:=Real.sqrt v
  let Q:=Real.sqrt a
  have hP:0≤P:=Real.sqrt_nonneg _
  have hQ:0≤Q:=Real.sqrt_nonneg _
  have hP2:P^2=v:=Real.sq_sqrt hv
  have hQ2:Q^2=a:=Real.sq_sqrt ha
  have hPK:P≤Real.sqrt K:=Real.sqrt_le_sqrt hvK
  have hQK:Q≤Real.sqrt K:=Real.sqrt_le_sqrt haK
  have hP3:P^3=v^((3:ℝ)/2):=by dsimp [P];rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hv];congr 1;norm_num
  have hQ3:Q^3=a^((3:ℝ)/2):=by dsimp [Q];rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast ha];congr 1;norm_num
  have hDiff:|P^3-Q^3|≤(P+Q)*|P^2-Q^2|:=by
    rw [show P^3-Q^3=(P-Q)*(P^2+P*Q+Q^2) by ring,
      show P^2-Q^2=(P-Q)*(P+Q) by ring,abs_mul,abs_mul,
      abs_of_nonneg (by positivity:0≤P^2+P*Q+Q^2),abs_of_nonneg (by positivity:0≤P+Q)]
    calc
      _≤|P-Q| *(P+Q)^2:=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hP hQ]) (abs_nonneg _)
      _=_:=by ring
  change |v^((3:ℝ)/2)-a^((3:ℝ)/2)|≤_
  rw [←hP3,←hQ3]
  rw [hP2,hQ2] at hDiff
  exact hDiff.trans ((mul_le_mul_of_nonneg_right (by linarith:P+Q≤2*Real.sqrt K) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hAbs (by positivity)))

/-- Actual physical s³ density scaling of the TF Euler profile. -/
theorem tf_weyl_density_scaling {s u:ℝ}(hs:0<s):
    s^3*tfWeylDensity u=tfWeylDensity (s^2*u):=by
  unfold tfWeylDensity
  have hm:max 0 (s^2*u)=s^2*max 0 u:=by
    by_cases h:0≤u
    · rw [max_eq_right h,max_eq_right (mul_nonneg (sq_nonneg _) h)]
    · have hu:u≤0:=le_of_not_ge h
      rw [max_eq_left hu,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu),mul_zero]
  rw [hm,Real.mul_rpow (sq_nonneg _) (le_max_left _ _),←Real.rpow_natCast_mul hs.le]
  rw [show (2:ℕ)*((3:ℝ)/2)=3 by norm_num]
  simp only [Real.rpow_ofNat]
  ring

/-- The TF Euler relation, actual scaled effective potential and
the elementary Weyl Lipschitz bound imply the precise normalized
outer-cell TF estimate, before comparison to hydrogen. -/
theorem tf_outer_normalized_density {M:ℕ}
    (R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ)(ν:ℝ)
    {Z ε B:ℝ}(hZ:1≤Z)(hε:0<ε)(hB:0≤B)
    (hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))
    (ha:∀ j,0≤α j)(ha1:∀ j,α j≤1)(hTot:(∑ j,α j)≤1)
    (hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3))(hν:|ν|≤B*Z^((4:ℝ)/3))
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y))
    (m:Fin M)(p:X)(hhi:dist p (R m)≤coreRadius Z ε)
    (hlo:innerRadius Z≤dist p (R m))(x:X)(hx:x∈ball (0:X) 4):
    let ℓ:=dist p (R m)
    let s:=outerScale Z ℓ
    |scaledDensity tf p s x-tfWeylCoeff*(α m)^((3:ℝ)/2)|≤
      (tfWeylCoeff*(2*Real.sqrt (11+2*B)))*
      (8*(Z*ℓ)^(-(1:ℝ)/2)+(2+2*B)*Z^((1:ℝ)/3)*ℓ):=by
  dsimp only
  let ℓ:=dist p (R m)
  let s:=outerScale Z ℓ
  let u:=s^2*tfEffectivePotential R α Z tf ν (p+s • x)
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hs:0<s:=Real.sqrt_pos.mpr (div_pos hℓ hz)
  have hDiff:=tf_scaled_effective_potential R α tf ν hZ hε hB hLarge hSep ha ha1 hTot hScreen hν m p hhi hlo x hx
  change |u-α m|≤8*(Z*ℓ)^(-(1:ℝ)/2)+(2+2*B)*Z^((1:ℝ)/3)*ℓ at hDiff
  have hT:1≤Z*ℓ:=by
    have H:=mul_le_mul_of_nonneg_left hlo hz.le
    unfold innerRadius at H
    have E:Z*Z^(-1+(1:ℝ)/20)=Z^((1:ℝ)/20):=by
      calc
        _=Z^(1:ℝ)*Z^(-1+(1:ℝ)/20):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hz];congr 1;ring
    rw [E] at H
    exact (Real.one_le_rpow hZ (by norm_num)).trans H
  have hT1:(Z*ℓ)^(-(1:ℝ)/2)≤1:=by
    have H:=Real.rpow_le_rpow_of_nonpos (show 0<(1:ℝ) by norm_num) hT (show -(1:ℝ)/2≤0 by norm_num)
    simpa using H
  have hScreen1:Z^((1:ℝ)/3)*ℓ≤1:=by
    have H:=mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg hz.le ((1:ℝ)/3))
    unfold coreRadius at H
    rw [←Real.rpow_add hz,show (1:ℝ)/3+(-(2:ℝ)/3-ε)=-(1:ℝ)/3-ε by ring] at H
    exact H.trans (Real.rpow_le_one_of_one_le_of_nonpos hZ (by linarith))
  have hU:u≤11+2*B:=by
    have H: u-α m≤|u-α m|:=le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left hScreen1 (by positivity:0≤2+2*B),ha1 m]
  have hLip:=tf_weyl_power_lipschitz (ha m) (by linarith [ha1 m]:α m≤11+2*B) hU
  change |scaledDensity tf p s x-tfWeylCoeff*(α m)^((3:ℝ)/2)|≤_
  unfold scaledDensity
  rw [hEuler (p+s • x),tf_weyl_density_scaling hs]
  change |tfWeylDensity u-tfWeylCoeff*(α m)^((3:ℝ)/2)|≤_
  unfold tfWeylDensity
  rw [←mul_sub,abs_mul,abs_of_nonneg tf_weyl_coeff_pos.le]
  calc
    _≤tfWeylCoeff*(2*Real.sqrt (11+2*B)*|u-α m|):=mul_le_mul_of_nonneg_left hLip tf_weyl_coeff_pos.le
    _≤tfWeylCoeff*(2*Real.sqrt (11+2*B)*(8*(Z*ℓ)^(-(1:ℝ)/2)+(2+2*B)*Z^((1:ℝ)/3)*ℓ)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiff (by positivity)) tf_weyl_coeff_pos.le
    _=_:=by ring

end
end ScottKinetic
#print axioms ScottKinetic.tf_weyl_coeff_pos
#print axioms ScottKinetic.tf_weyl_power_lipschitz
#print axioms ScottKinetic.tf_weyl_density_scaling
#print axioms ScottKinetic.tf_outer_normalized_density
