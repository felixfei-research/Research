import ScottTFScreening

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

def tfHartreeEnergy (tf:X→ℝ):ℝ:=(∫ x,tf x*tfScreen tf x)/2

def tfKineticBudgetConst (k:ℝ):ℝ:=max 1 (((tfNearConst+1)/k)^((3:ℝ)/2))

/-- Scalar Young absorption in the exact TF kinetic exponent. -/
theorem tf_kinetic_scalar_budget {k c y:ℝ}(hk:0<k)(hc:0≤c)(hy:0≤y)
    (h:k*y^((5:ℝ)/3)≤c*y+1):
    y≤max 1 (((c+1)/k)^((3:ℝ)/2)):=by
  by_cases hy1:y≤1
  · exact hy1.trans (le_max_left _ _)
  · have H:1≤y:=le_of_not_ge hy1
    have hy0:0<y:=zero_lt_one.trans_le H
    have E:y^((5:ℝ)/3)=y*y^((2:ℝ)/3):=by
      calc
        _=y^(1:ℝ)*y^((2:ℝ)/3):=by rw [←Real.rpow_add hy0];congr 1;ring
        _=_:=by rw [Real.rpow_one]
    rw [E] at h
    have h' : y*(k*y^((2:ℝ)/3))≤y*(c+1):=by nlinarith only [h,H]
    have hy2:k*y^((2:ℝ)/3)≤c+1:=le_of_mul_le_mul_left h' hy0
    have hb:y^((2:ℝ)/3)≤(c+1)/k:=(le_div_iff₀ hk).mpr (by nlinarith only [hy2])
    have hp:=Real.rpow_le_rpow (Real.rpow_nonneg hy _) hb (by norm_num:0≤(3:ℝ)/2)
    rw [←Real.rpow_mul hy,show (2:ℝ)/3*(3/2)=1 by norm_num,Real.rpow_one] at hp
    exact hp.trans (le_max_right _ _)

/-- Physical TF variational nonpositive energy and total charge/mass
imply the kinetic L5/3 estimate without imposing a pre-existing
global screening bound. Actual Hartree term is nonnegative; the
external variational input is the single nonpositive-energy inequality. -/
theorem tf_kinetic_from_energy {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    (tf:X→ℝ)(hn:∀ y,0≤tf y)(hm:Measurable tf)(hI:Integrable tf)
    (hLp:MemLp tf (ENNReal.ofReal (5/3:ℝ)) volume)
    {Z k:ℝ}(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (hMass:(∫ y,tf y)≤Z)
    (hEnergy:k*(∫ y,tf y^((5:ℝ)/3))+tfHartreeEnergy tf-
      (∑ j,α j*Z*tfScreen tf (R j))≤0):
    tfKineticNorm tf≤tfKineticBudgetConst k*Z^((7:ℝ)/5):=by
  let t:=tfKineticNorm tf
  let D:=∫ y,tf y^((5:ℝ)/3)
  let P:=Z^((7:ℝ)/5)
  let C:=tfNearConst
  have hC:0≤C:=Real.rpow_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le) _
  have hP:0<P:=Real.rpow_pos_of_pos hZ _
  have hD:0≤D:=integral_nonneg (fun y=>Real.rpow_nonneg (hn y) _)
  have ht:0≤t:=Real.rpow_nonneg hD _
  have hDT:t^((5:ℝ)/3)=D:=by
    dsimp [t,tfKineticNorm,D]
    rw [←Real.rpow_mul hD,show (3:ℝ)/5*(5/3)=1 by norm_num,Real.rpow_one]
  have hHartree:0≤tfHartreeEnergy tf:=by
    unfold tfHartreeEnergy
    apply div_nonneg _ (by norm_num)
    apply integral_nonneg
    intro x
    exact mul_nonneg (hn x) (integral_nonneg (fun y=>div_nonneg (hn y) dist_nonneg))
  let r:=Z^(-(1:ℝ)/3)
  have hr:0<r:=Real.rpow_pos_of_pos hZ _
  have hScreen:∀ x,tfScreen tf x≤t*C*Z^(-(1:ℝ)/15)+Z^((4:ℝ)/3):=by
    intro x
    have H:tfScreen tf x≤t*C*r^((1:ℝ)/5)+(∫ y,tf y)/r:=(tf_screen_near_far tf hn hm hI hLp hr x).2.2
    calc
      _≤t*C*r^((1:ℝ)/5)+Z/r:=H.trans (add_le_add_left (div_le_div_of_nonneg_right hMass hr.le) _)
      _=_:=by
        dsimp [r]
        rw [←Real.rpow_mul hZ.le,show (-(1:ℝ)/3)*(1/5)=-(1:ℝ)/15 by ring]
        rw [show Z/Z^(-(1:ℝ)/3)=Z^((4:ℝ)/3) by
          calc
            _=Z^(1:ℝ)/Z^(-(1:ℝ)/3):=by rw [Real.rpow_one]
            _=_:=by rw [←Real.rpow_sub hZ];congr 1;ring]
  let Y:=t*C*Z^(-(1:ℝ)/15)+Z^((4:ℝ)/3)
  have hY:0≤Y:=by dsimp [Y];positivity
  have hAttr:(∑ j,α j*Z*tfScreen tf (R j))≤Z*Y:=by
    calc
      _≤∑ j,α j*Z*Y:=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hScreen (R j)) (mul_nonneg (ha j) hZ.le))
      _=(∑ j,α j)*(Z*Y):=by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
      _≤1*(Z*Y):=mul_le_mul_of_nonneg_right hTot (mul_nonneg hZ.le hY)
      _=_:=by ring
  have hEnergy':k*D≤Z*Y:=by linarith only [hEnergy,hHartree,hAttr]
  have hPow:P^((5:ℝ)/3)=Z^((7:ℝ)/3):=by
    dsimp [P]
    rw [←Real.rpow_mul hZ.le];congr 1;ring
  have hPowPos:0<Z^((7:ℝ)/3):=Real.rpow_pos_of_pos hZ _
  let y:=t/P
  have hy:0≤y:=div_nonneg ht hP.le
  have hY2:Z*Y=C*t*Z^((14:ℝ)/15)+Z^((7:ℝ)/3):=by
    dsimp [Y]
    calc
      _=C*t*(Z^(1:ℝ)*Z^(-(1:ℝ)/15))+(Z^(1:ℝ)*Z^((4:ℝ)/3)):=by rw [Real.rpow_one];ring
      _=_:=by rw [←Real.rpow_add hZ,←Real.rpow_add hZ,
        show (1:ℝ)+(-(1:ℝ)/15)=14/15 by ring,show (1:ℝ)+4/3=7/3 by ring]
  have hZP:P*Z^((14:ℝ)/15)=Z^((7:ℝ)/3):=by
    dsimp [P];rw [←Real.rpow_add hZ];congr 1;ring
  have hTY:t=y*P:=by dsimp [y];field_simp [hP.ne']
  have hD2:D=y^((5:ℝ)/3)*Z^((7:ℝ)/3):=by
    rw [←hDT,hTY,Real.mul_rpow hy hP.le,hPow]
  rw [hD2,hY2,hTY] at hEnergy'
  have hE':k*y^((5:ℝ)/3)*Z^((7:ℝ)/3)≤(C*y+1)*Z^((7:ℝ)/3):=by
    calc
      _=k*(y^((5:ℝ)/3)*Z^((7:ℝ)/3)):=by ring
      _≤_:=hEnergy'.trans (by rw [show C*(y*P)*Z^((14:ℝ)/15)=C*y*(P*Z^((14:ℝ)/15)) by ring,hZP];ring_nf;exact le_rfl)
  have hScalar:=le_of_mul_le_mul_right hE' hPowPos
  have hB:=tf_kinetic_scalar_budget hk hC hy hScalar
  change t≤tfKineticBudgetConst k*P
  rw [hTY]
  exact mul_le_mul_of_nonneg_right hB hP.le

end
end ScottKinetic
#print axioms ScottKinetic.tf_kinetic_scalar_budget
#print axioms ScottKinetic.tf_kinetic_from_energy
