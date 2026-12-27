import ScottTFOuterGeometry

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 900000

def tfScreen (tf:X→ℝ)(x:X):ℝ:=∫ y,tf y/dist x y

def tfBarePotential {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ)(x:X):ℝ:=
  ∑ j,α j*Z/dist x (R j)

def tfEffectivePotential {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ)(tf:X→ℝ)(ν:ℝ)(x:X):ℝ:=
  tfBarePotential R α Z x-tfScreen tf x+ν

/-- The actual other nuclear Coulomb terms on an outer cell are
O(Z^(4/3)); the coefficient is controlled by total charge. -/
theorem tf_other_potential_scaled {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    {Z ℓ:ℝ}(hZ:0<Z)(hℓ:0<ℓ)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (m:Fin M)(y:X)
    (hFar:∀ j,j≠m→Z^(-(1:ℝ)/3)/2≤dist y (R j)):
    0≤(outerScale Z ℓ)^2*(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j)) ∧
    (outerScale Z ℓ)^2*(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j))≤
      2*Z^((1:ℝ)/3)*ℓ:=by
  classical
  let s:=outerScale Z ℓ
  have hs2:s^2=ℓ/Z:=Real.sq_sqrt (div_nonneg hℓ.le hZ.le)
  have hS:0≤(∑ j ∈ Finset.univ.erase m,α j):=Finset.sum_nonneg (fun j _=>ha j)
  have hS1:(∑ j ∈ Finset.univ.erase m,α j)≤1:=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _=>ha j)).trans hTot
  have hK:0<Z^(-(1:ℝ)/3)/2:=half_pos (Real.rpow_pos_of_pos hZ _)
  have hInv:(Z^(-(1:ℝ)/3)/2)⁻¹=2*Z^((1:ℝ)/3):=by
    rw [inv_div,show -(1:ℝ)/3=-((1:ℝ)/3) by ring,Real.rpow_neg hZ.le,div_inv_eq_mul]
  constructor
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _=>div_nonneg (mul_nonneg (ha j) hZ.le) dist_nonneg))
  · have H:(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j))≤
      (2*Z^((1:ℝ)/3)*Z)*(∑ j ∈ Finset.univ.erase m,α j):=by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hF:=hFar j (Finset.mem_erase.mp hj).1
      have hd:0<dist y (R j):=hK.trans_le hF
      have I: (dist y (R j))⁻¹≤(Z^(-(1:ℝ)/3)/2)⁻¹:=inv_anti₀ hK hF
      rw [hInv] at I
      calc
        _=α j*Z*(dist y (R j))⁻¹:=by rw [div_eq_mul_inv]
        _≤α j*Z*(2*Z^((1:ℝ)/3)):=mul_le_mul_of_nonneg_left I (mul_nonneg (ha j) hZ.le)
        _=_:=by ring
    have H2:=mul_le_mul_of_nonneg_left H (sq_nonneg s)
    change s^2*(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j))≤_
    calc
      _≤s^2*((2*Z^((1:ℝ)/3)*Z)*(∑ j ∈ Finset.univ.erase m,α j)):=H2
      _≤s^2*((2*Z^((1:ℝ)/3)*Z)*1):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1 (by positivity)) (sq_nonneg s)
      _=_:=by rw [hs2];field_simp [hZ.ne']

theorem tf_scaled_screen_budget {Z ℓ B v:ℝ}
    (hZ:0<Z)(hℓ:0<ℓ)(hB:0≤B)(hv:|v|≤B*Z^((4:ℝ)/3)):
    |(outerScale Z ℓ)^2*v|≤B*Z^((1:ℝ)/3)*ℓ:=by
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),show (outerScale Z ℓ)^2=ℓ/Z by exact Real.sq_sqrt (div_nonneg hℓ.le hZ.le)]
  calc
    _≤ℓ/Z*(B*Z^((4:ℝ)/3)):=mul_le_mul_of_nonneg_left hv (div_nonneg hℓ.le hZ.le)
    _=B*ℓ*(Z^(-1:ℝ)*Z^((4:ℝ)/3)):=by rw [Real.rpow_neg_one,div_eq_mul_inv];ring
    _=_:=by rw [←Real.rpow_add hZ,show (-1:ℝ)+4/3=1/3 by ring];ring

/-- Actual scaled TF potential differs from the charge fraction
by the precise near-pole variation plus screened far terms.
The global screening and chemical potential bounds are inputs
here, with the literal TF convolution and actual nuclear sum. -/
theorem tf_scaled_effective_potential {M:ℕ}
    (R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ)(ν:ℝ)
    {Z ε B:ℝ}(hZ:1≤Z)(hε:0<ε)(hB:0≤B)
    (hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))
    (ha:∀ j,0≤α j)(ha1:∀ j,α j≤1)(hTot:(∑ j,α j)≤1)
    (hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3))(hν:|ν|≤B*Z^((4:ℝ)/3))
    (m:Fin M)(p:X)(hhi:dist p (R m)≤coreRadius Z ε)
    (hlo:innerRadius Z≤dist p (R m))(x:X)(hx:x∈ball (0:X) 4):
    let ℓ:=dist p (R m)
    let s:=outerScale Z ℓ
    |s^2*tfEffectivePotential R α Z tf ν (p+s • x)-α m|≤
      8*(Z*ℓ)^(-(1:ℝ)/2)+(2+2*B)*Z^((1:ℝ)/3)*ℓ:=by
  classical
  dsimp only
  let ℓ:=dist p (R m)
  let s:=outerScale Z ℓ
  let y:=p+s • x
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hSep':∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j):=by
    intro i j hij
    have hlarge:64≤Z^((1:ℝ)/3):=hLarge.trans (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num))
    have hR:coreRadius Z ε≤Z^(-(2:ℝ)/3):=Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
    have HP:Z^(-(1:ℝ)/3)≤1/64:=by
      rw [show -(1:ℝ)/3=-((1:ℝ)/3) by ring,Real.rpow_neg hz.le]
      simpa [one_div] using (inv_anti₀ (by norm_num:0<(64:ℝ)) hlarge)
    have HJ:Z^(-(2:ℝ)/3)=Z^(-(1:ℝ)/3)*Z^(-(1:ℝ)/3):=by rw [←Real.rpow_add hz];congr 1;ring
    rw [HJ] at hR
    have HK:=mul_le_mul_of_nonneg_left HP (Real.rpow_nonneg hz.le (-(1:ℝ)/3))
    exact (by nlinarith [Real.rpow_nonneg hz.le (-(1:ℝ)/3)]:2*coreRadius Z ε≤Z^(-(1:ℝ)/3)).trans (hSep i j hij)
  have hGeom:=physical_outer_geometry_from_separation R hz hLarge hSep' m p hhi hlo
  have hNear:=tf_near_potential_scaled hz hℓ hGeom.2 p (R m) rfl (α m) (ha m) (ha1 m) x hx
  have hFar:=tf_other_center_distance R hZ hε hLarge hSep m p hhi hlo x hx
  have hOther:=tf_other_potential_scaled R α hz hℓ ha hTot m y hFar
  have hS:=tf_scaled_screen_budget hz hℓ hB (hScreen y)
  have hN:=tf_scaled_screen_budget hz hℓ hB hν
  change |s^2*tfEffectivePotential R α Z tf ν y-α m|≤_
  unfold tfEffectivePotential tfBarePotential
  have hSplit:(∑ j,α j*Z/dist y (R j))=α m*Z/dist y (R m)+(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j)):=by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ m),add_comm]
  rw [hSplit]
  let A:=s^2*(α m*Z/dist y (R m))-α m
  let D:=s^2*(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j))
  let S:=s^2*tfScreen tf y
  let N:=s^2*ν
  rw [show s^2*(α m*Z/dist y (R m)+(∑ j ∈ Finset.univ.erase m,α j*Z/dist y (R j))-tfScreen tf y+ν)-α m=(A+D)+(-S)+N by dsimp [A,D,S,N];ring]
  change |(A+D)+(-S)+N|≤_
  have H: |(A+D)+(-S)+N|≤|A|+|D|+|S|+|N|:=by
    calc
      _≤|(A+D)+(-S)|+|N|:=abs_add_le _ _
      _≤(|A+D|+|-S|)+|N|:=add_le_add_right (abs_add_le _ _) _
      _≤(|A|+|D|+|-S|)+|N|:=add_le_add_right (add_le_add_right (abs_add_le _ _) _) _
      _=_:=by rw [abs_neg]
  have hNear':|A|≤8*(Z*ℓ)^(-(1:ℝ)/2):=hNear
  have hOther':|D|≤2*Z^((1:ℝ)/3)*ℓ:=by rw [abs_of_nonneg hOther.1];exact hOther.2
  have hS':|S|≤B*Z^((1:ℝ)/3)*ℓ:=hS
  have hN':|N|≤B*Z^((1:ℝ)/3)*ℓ:=hN
  exact H.trans (by linarith)

end
end ScottKinetic
#print axioms ScottKinetic.tf_other_potential_scaled
#print axioms ScottKinetic.tf_scaled_screen_budget
#print axioms ScottKinetic.tf_scaled_effective_potential
