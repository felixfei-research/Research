import ScottActualPointwiseInterpolation

namespace ScottActual
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology

def innerRadius (Z:ℝ):ℝ:=Z^(-1+(1:ℝ)/20)
def coreRadius (Z ε:ℝ):ℝ:=Z^(-(2:ℝ)/3-ε)
def innerError (Z L κ:ℝ):ℝ:=
  Z^(-(1:ℝ)/6+κ/2)*L^((5:ℝ)/4)+
  Z^(-1+κ/2)*L^(3:ℝ)+
  Z^(-(1:ℝ)/3+κ)*L^(3:ℝ)+
  Z^(-1+κ)*L^((9:ℝ)/2)

def innerCoeff:ℝ:= (2:ℝ)^((5:ℝ)/4)+(2:ℝ)^(3:ℝ)+(2:ℝ)^(3:ℝ)+(2:ℝ)^((9:ℝ)/2)

theorem innerCoeff_pos:0 < innerCoeff:=by unfold innerCoeff;positivity

/-- Actual cell-distance growth after the nuclear scaling: if the
physical radius is at most Z^{-1+1/20}, then L=1+Zℓ≤2Z^{1/20}. -/
theorem inner_cell_length_bound {Z ℓ:ℝ}(hZ:1≤Z)(hℓ:0≤ℓ)(h:ℓ≤ innerRadius Z):
    0<1+Z*ℓ ∧ 1+Z*ℓ≤2*Z^((1:ℝ)/20) := by
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hp:1≤Z^((1:ℝ)/20):=by
    simpa using Real.rpow_le_rpow_of_exponent_le hZ (by norm_num : (0:ℝ)≤1/20)
  have hmul:=mul_le_mul_of_nonneg_left h hz.le
  unfold innerRadius at hmul
  have HE:Z*Z^(-1+(1:ℝ)/20)=Z^((1:ℝ)/20):=by
    calc
      Z*Z^(-1+(1:ℝ)/20)=Z^(1:ℝ)*Z^(-1+(1:ℝ)/20):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hz];congr 1;ring
  rw [HE] at hmul
  exact ⟨by positivity,by linarith⟩

/-- Bound each actual normalized local Scott contribution using L≤2Z^β. -/
theorem inner_term_bound {Z L a b:ℝ}(hZ:1≤Z)(hL:0<L)(hLen:L≤2*Z^((1:ℝ)/20))
    (hb:0≤b)(hExp:a+b/20≤-(1:ℝ)/12):
    Z^a*L^b≤(2:ℝ)^b*Z^(-(1:ℝ)/12) := by
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have H:=Real.rpow_le_rpow hL.le hLen hb
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hz.le _),
    ←Real.rpow_mul hz.le] at H
  calc
    _≤Z^a*((2:ℝ)^b*Z^((1:ℝ)/20*b)):=mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hz.le _)
    _=(2:ℝ)^b*Z^(a+b/20):=by
      rw [show Z^a*((2:ℝ)^b*Z^((1:ℝ)/20*b))=(2:ℝ)^b*(Z^a*Z^((1:ℝ)/20*b)) by ring,
        ←Real.rpow_add hz];congr 2;ring
    _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hExp) (by positivity)

theorem actual_inner_normalized_error_bound {Z L κ:ℝ}(hZ:1≤Z)(hL:0<L)
    (hLen:L≤2*Z^((1:ℝ)/20))(hκ:κ≤(1:ℝ)/100):
    innerError Z L κ≤ innerCoeff*Z^(-(1:ℝ)/12) := by
  have E₁:=inner_term_bound (a:=-(1:ℝ)/6+κ/2) (b:=(5:ℝ)/4) hZ hL hLen (by norm_num) (by linarith)
  have E₂:=inner_term_bound (a:=-1+κ/2) (b:=(3:ℝ)) hZ hL hLen (by norm_num) (by linarith)
  have E₃:=inner_term_bound (a:=-(1:ℝ)/3+κ) (b:=(3:ℝ)) hZ hL hLen (by norm_num) (by linarith)
  have E₄:=inner_term_bound (a:=-1+κ) (b:=(9:ℝ)/2) hZ hL hLen (by norm_num) (by linarith)
  unfold innerError innerCoeff
  linarith only [E₁,E₂,E₃,E₄]

def outerScale (Z ℓ:ℝ):ℝ:=Real.sqrt (ℓ/Z)

def outerSmall (Z ℓ δ:ℝ):ℝ:=ℓ*Z^((2:ℝ)/3-δ)

def outerChoice (Z ℓ δ:ℝ):ℝ:=(outerSmall Z ℓ δ)^((2:ℝ)/3)

def outerError (Z ℓ δ:ℝ):ℝ:=
  (outerChoice Z ℓ δ)^((1:ℝ)/2)+(outerChoice Z ℓ δ)⁻¹*outerSmall Z ℓ δ+
  (Z*ℓ)^(-(1:ℝ)/2)+Z^((1:ℝ)/3)*ℓ+(Z*ℓ)^(-1:ℝ)

/-- Exact optimization of the free Ivrii perturbation parameter. -/
theorem actual_outer_choice_eq {Z ℓ δ:ℝ}(hZ:0<Z)(hℓ:0<ℓ):
    (outerChoice Z ℓ δ)^((1:ℝ)/2)+(outerChoice Z ℓ δ)⁻¹*outerSmall Z ℓ δ=
      2*(outerSmall Z ℓ δ)^((1:ℝ)/3) := by
  let w:=outerSmall Z ℓ δ
  have hw:0<w:=by dsimp [w,outerSmall];positivity
  change (w^((2:ℝ)/3))^((1:ℝ)/2)+(w^((2:ℝ)/3))⁻¹*w=2*w^((1:ℝ)/3)
  rw [←Real.rpow_mul hw.le,←Real.rpow_neg hw.le]
  have E₁:(2:ℝ)/3*(1/2)=1/3:=by norm_num
  rw [E₁]
  have E₂:w^(-((2:ℝ)/3))*w=w^((1:ℝ)/3):=by
    calc
      w^(-((2:ℝ)/3))*w=w^(-((2:ℝ)/3))*w^(1:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hw];congr 1;ring
  rw [E₂]
  ring

theorem actual_outer_normalized_error_bound {Z ℓ δ ε:ℝ}(hZ:1≤Z)
    (hδ:0≤δ)(hε:0<ε)(hℓlo:innerRadius Z≤ℓ)(hℓhi:ℓ≤coreRadius Z ε):
    outerError Z ℓ δ≤2*Z^(-ε/3)+3*Z^(-(1:ℝ)/40) := by
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hℓlo
  have hZℓ:Z^((1:ℝ)/20)≤Z*ℓ:=by
    have H:=mul_le_mul_of_nonneg_left hℓlo hz.le
    unfold innerRadius at H
    have E:Z*Z^(-1+(1:ℝ)/20)=Z^((1:ℝ)/20):=by
      calc
      Z*Z^(-1+(1:ℝ)/20)=Z^(1:ℝ)*Z^(-1+(1:ℝ)/20):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hz];congr 1;ring
    rwa [E] at H
  have hSmall:outerSmall Z ℓ δ≤Z^(-ε):=by
    unfold outerSmall coreRadius at *
    calc
      _≤Z^(-(2:ℝ)/3-ε)*Z^((2:ℝ)/3-δ):=mul_le_mul_of_nonneg_right hℓhi (by positivity)
      _=Z^(-ε-δ):=by rw [←Real.rpow_add hz];congr 1;ring
      _≤_:=Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  have E₁:(outerSmall Z ℓ δ)^((1:ℝ)/3)≤Z^(-ε/3):=by
    have H:=Real.rpow_le_rpow (by unfold outerSmall;positivity) hSmall (by norm_num :0≤(1:ℝ)/3)
    rw [←Real.rpow_mul hz.le] at H
    convert H using 2;ring
  have E₂:(Z*ℓ)^(-(1:ℝ)/2)≤Z^(-(1:ℝ)/40):=by
    have H:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz _) hZℓ (by norm_num : -(1:ℝ)/2≤0)
    rw [←Real.rpow_mul hz.le] at H
    convert H using 2;ring
  have E₃:Z^((1:ℝ)/3)*ℓ≤Z^(-(1:ℝ)/40):=by
    calc
      _≤Z^((1:ℝ)/3)*Z^(-(2:ℝ)/3-ε):=mul_le_mul_of_nonneg_left hℓhi (by positivity)
      _=Z^(-(1:ℝ)/3-ε):=by rw [←Real.rpow_add hz];congr 1;ring
      _≤_:=Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  have E₄:(Z*ℓ)^(-1:ℝ)≤Z^(-(1:ℝ)/40):=by
    have H:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz _) hZℓ (by norm_num : (-1:ℝ)≤0)
    rw [←Real.rpow_mul hz.le] at H
    have J:Z^((1:ℝ)/20*(-1))≤Z^(-(1:ℝ)/40):=
      Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
    exact H.trans J
  unfold outerError
  rw [actual_outer_choice_eq hz hℓ]
  linarith only [E₁,E₂,E₃,E₄]

def finalExponent (ε:ℝ):ℝ:=min ((1:ℝ)/280) (ε/21)

theorem finalExponent_pos {ε:ℝ}(hε:0<ε):0<finalExponent ε:=by
  unfold finalExponent; exact lt_min (by norm_num) (by positivity)

theorem outer_error_bound_at_final_exponent {Z ℓ δ ε:ℝ}(hZ:1≤Z)
    (hδ:0≤δ)(hε:0<ε)(hℓlo:innerRadius Z≤ℓ)(hℓhi:ℓ≤coreRadius Z ε):
    outerError Z ℓ δ≤5*Z^(-7*finalExponent ε) := by
  have he₁:7*finalExponent ε≤ε/3:=by
    unfold finalExponent;linarith [min_le_right ((1:ℝ)/280) (ε/21)]
  have he₂:7*finalExponent ε≤(1:ℝ)/40:=by
    unfold finalExponent;linarith [min_le_left ((1:ℝ)/280) (ε/21)]
  have H₁:=Real.rpow_le_rpow_of_exponent_le hZ (show -ε/3≤ -7*finalExponent ε by linarith)
  have H₂:=Real.rpow_le_rpow_of_exponent_le hZ (show -(1:ℝ)/40≤ -7*finalExponent ε by linarith)
  exact (actual_outer_normalized_error_bound hZ hδ hε hℓlo hℓhi).trans (by linarith)

theorem inner_error_bound_at_final_exponent {Z L κ ε:ℝ}(hZ:1≤Z)(hL:0<L)
    (hLen:L≤2*Z^((1:ℝ)/20))(hκ:κ≤(1:ℝ)/100):
    innerError Z L κ≤ innerCoeff*Z^(-7*finalExponent ε) := by
  have he:7*finalExponent ε≤(1:ℝ)/12:=by
    unfold finalExponent;linarith [min_le_left ((1:ℝ)/280) (ε/21)]
  exact (actual_inner_normalized_error_bound hZ hL hLen hκ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) innerCoeff_pos.le)

end
end ScottActual
#print axioms ScottActual.inner_cell_length_bound
#print axioms ScottActual.inner_term_bound
#print axioms ScottActual.actual_inner_normalized_error_bound
#print axioms ScottActual.actual_outer_choice_eq
#print axioms ScottActual.actual_outer_normalized_error_bound
#print axioms ScottActual.outer_error_bound_at_final_exponent
#print axioms ScottActual.inner_error_bound_at_final_exponent
