import ScottPhysicalScottWithHydrogen

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
set_option maxHeartbeats 750000

/-- Actual geometric range for equation (5.7), first branch, in
Ivrii arXiv:1906.00611v4. -/
theorem ivrii_outer_radius_geometry {Z ℓ ε δ:ℝ}(hZ:1≤Z)(hε:0<ε)(hδ:0≤δ)
    (hlo:innerRadius Z≤ℓ)(hhi:ℓ≤coreRadius Z ε):
    Z^(-1:ℝ)≤ℓ ∧ ℓ≤Z^(-(1:ℝ)/3) ∧
    Z^(-(5:ℝ)/18-δ)*ℓ^((5:ℝ)/6)≤4*outerScale Z ℓ:=by
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hL:(Z^(-1:ℝ))≤ℓ:=(Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)).trans hlo
  have hU:ℓ≤Z^(-(1:ℝ)/3):=hhi.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith))
  have hR:ℓ^((1:ℝ)/3)≤Z^(-(2:ℝ)/9-ε/3):=by
    have h:=Real.rpow_le_rpow hℓ.le hhi (by norm_num:0≤(1:ℝ)/3)
    unfold coreRadius at h
    rw [←Real.rpow_mul hz.le] at h
    have E:(-(2:ℝ)/3-ε)*(1/3)=-(2:ℝ)/9-ε/3:=by ring
    rw [E] at h
    exact h
  have hR2:ℓ^((1:ℝ)/3)≤Z^(-(2:ℝ)/9+δ):=
    hR.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith))
  have H:Z^(-(5:ℝ)/18-δ)*ℓ^((5:ℝ)/6)≤outerScale Z ℓ:=by
    unfold outerScale
    rw [Real.sqrt_eq_rpow,Real.div_rpow hℓ.le hz.le]
    rw [show ℓ^((1:ℝ)/2)/Z^((1:ℝ)/2)=ℓ^((1:ℝ)/2)*(Z^((1:ℝ)/2))⁻¹ by rfl,←Real.rpow_neg hz.le]
    have he:Z^(-(5:ℝ)/18-δ)*ℓ^((5:ℝ)/6)=
      Z^(-(5:ℝ)/18-δ)*(ℓ^((1:ℝ)/2)*ℓ^((1:ℝ)/3)):=by rw [←Real.rpow_add hℓ];congr 2;ring
    rw [he]
    calc
      _≤Z^(-(5:ℝ)/18-δ)*(ℓ^((1:ℝ)/2)*Z^(-(2:ℝ)/9+δ)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2 (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg hz.le _)
      _=ℓ^((1:ℝ)/2)*Z^(-(1:ℝ)/2):=by
        rw [show Z^(-(5:ℝ)/18-δ)*(ℓ^((1:ℝ)/2)*Z^(-(2:ℝ)/9+δ))=
          ℓ^((1:ℝ)/2)*(Z^(-(5:ℝ)/18-δ)*Z^(-(2:ℝ)/9+δ)) by ring,
          ←Real.rpow_add hz];congr 2;ring
      _=ℓ^((1:ℝ)/2)*Z^(-((1:ℝ)/2)):=by congr 2;ring
  have hs:0≤outerScale Z ℓ:=Real.sqrt_nonneg _
  exact ⟨hL,hU,H.trans (by linarith)⟩

/-- Exact local radius p=4s scaling of the first branch of (5.7):
no asymptotic exponents or dimensions are inserted by assumption. -/
theorem ivrii_outer_first_branch_exact {Z ℓ:ℝ}(hZ:0<Z)(hℓ:0<ℓ)(δ:ℝ):
    (4*outerScale Z ℓ)^2*ℓ^(-(2:ℝ)/3)*Z^((11:ℝ)/9-δ/3)+
    (4*outerScale Z ℓ)^3*Z*ℓ^(-2:ℝ)=
      16*(outerSmall Z ℓ δ)^((1:ℝ)/3)+64*(Z*ℓ)^(-(1:ℝ)/2):=by
  unfold outerScale outerSmall
  rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg hℓ.le hZ.le),Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (div_nonneg hℓ.le hZ.le)]
  have E1:ℓ/Z*ℓ^(-(2:ℝ)/3)*Z^((11:ℝ)/9-δ/3)=(ℓ*Z^((2:ℝ)/3-δ))^((1:ℝ)/3):=by
    rw [Real.mul_rpow hℓ.le (Real.rpow_nonneg hZ.le _),←Real.rpow_mul hZ.le,div_eq_mul_inv]
    calc
      _=(ℓ^(1:ℝ)*ℓ^(-(2:ℝ)/3))*(Z^(-1:ℝ)*Z^((11:ℝ)/9-δ/3)):=by rw [Real.rpow_one,Real.rpow_neg_one];ring
      _=_:=by rw [←Real.rpow_add hℓ,←Real.rpow_add hZ];congr 1 <;> congr 1 <;> try ring
  have E2:(ℓ/Z)^((3:ℝ)/2)*Z*ℓ^(-2:ℝ)=(Z*ℓ)^(-(1:ℝ)/2):=by
    rw [Real.div_rpow hℓ.le hZ.le,div_eq_mul_inv,←Real.rpow_neg hZ.le,Real.mul_rpow hZ.le hℓ.le]
    calc
      _=(ℓ^((3:ℝ)/2)*ℓ^(-2:ℝ))*(Z^(-((3:ℝ)/2))*Z^(1:ℝ)):=by rw [Real.rpow_one];ring
      _=_:=by
        rw [←Real.rpow_add hℓ,←Real.rpow_add hZ]
        rw [mul_comm]
        congr 1 <;> congr 1 <;> ring
  have he:(1:ℝ)/2*↑(3:ℕ)=3/2:=by norm_num
  rw [he]
  calc
    _=16*(ℓ/Z*ℓ^(-(2:ℝ)/3)*Z^((11:ℝ)/9-δ/3))+64*((ℓ/Z)^((3:ℝ)/2)*Z*ℓ^(-2:ℝ)):=by ring
    _=_:=by rw [E1,E2]

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_outer_radius_geometry
#print axioms ScottKinetic.ivrii_outer_first_branch_exact
