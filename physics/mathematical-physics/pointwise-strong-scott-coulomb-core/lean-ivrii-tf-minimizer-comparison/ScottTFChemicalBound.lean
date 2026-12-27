import ScottTFChemicalNegative

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

/-- A positive uniform density on Euclidean three-space is
incompatible with integrability, using actual ball volume growth. -/
theorem tf_no_positive_uniform_density (tf:X→ℝ)(hI:Integrable tf)
    {c:ℝ}(hc:0<c)(h:∀ x,c≤tf x):False:=by
  let m:=∫ x,tf x
  let V:=unitVolume
  have hV:0<V:=unitVolume_pos
  have hm:0≤m:=integral_nonneg (fun x=>hc.le.trans (h x))
  let r:=1+m/(c*V)
  have hcv:0<c*V:=mul_pos hc hV
  have hr1:1≤r:=by dsimp [r];linarith [div_nonneg hm hcv.le]
  have hr:0<r:=zero_lt_one.trans_le hr1
  have hConst:IntegrableOn (fun _:X=>c) (ball 0 r):=integrableOn_const measure_ball_lt_top.ne
  have hLoc:=setIntegral_mono_on hConst hI.integrableOn measurableSet_ball (fun x _=>h x)
  rw [setIntegral_const,smul_eq_mul,real_ball_volume 0 hr] at hLoc
  have hInt:(∫ x in ball (0:X) r,tf x)≤m:=setIntegral_le_integral hI (ae_of_all _ (fun x=>hc.le.trans (h x)))
  have hSmall:r^3*V*c≤m:=hLoc.trans hInt
  have hR3:r≤r^3:=by nlinarith only [hr1,mul_nonneg (show 0≤r-1 by linarith) (show 0≤r^2 by positivity),sq_nonneg (r-1)]
  have H:=mul_le_mul_of_nonneg_right hR3 hcv.le
  have hBig:r*c*V=c*V+m:=by dsimp [r];field_simp [hcv.ne'] <;> ring
  nlinarith only [hSmall,H,hBig,hcv]

/-- Upper chemical potential bound from actual TF Euler density
and the already derived global screening bound. -/
theorem tf_chemical_upper {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ)
    {Z ν B:ℝ}(hZ:0<Z)(ha:∀ j,0≤α j)(hI:Integrable tf)
    (hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3))
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y)):
    ν≤B*Z^((4:ℝ)/3):=by
  by_contra! H
  let c:=ν-B*Z^((4:ℝ)/3)
  have hc:0<c:=sub_pos.mpr H
  have hV:∀ y,0≤tfBarePotential R α Z y:=fun y=>
    Finset.sum_nonneg (fun j _=>div_nonneg (mul_nonneg (ha j) hZ.le) dist_nonneg)
  have hPos:∀ y,c≤tfEffectivePotential R α Z tf ν y:=by
    intro y
    have HS:tfScreen tf y≤B*Z^((4:ℝ)/3):=(le_abs_self _).trans (hScreen y)
    dsimp [c,tfEffectivePotential]
    linarith only [HS,hV y]
  apply tf_no_positive_uniform_density tf hI (mul_pos tf_weyl_coeff_pos (Real.rpow_pos_of_pos hc ((3:ℝ)/2)))
  intro x
  rw [hEuler x]
  unfold tfWeylDensity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc.le
    ((hPos x).trans (le_max_right _ _)) (by norm_num)) tf_weyl_coeff_pos.le

def tfChemicalNegativeConst (M:ℕ)(χ:ℝ):ℝ:=
  (tfWeylCoeff*(2*unitVolume*M)/χ)^((2:ℝ)/3)

theorem tf_chemical_negative_bound {M:ℕ}(hM:0<M)
    (R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ){Z τ χ:ℝ}
    (hZ:0<Z)(hτ:0<τ)(hχ:0<χ)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (hn:∀ y,0≤tf y)(hI:Integrable tf)(hMass:χ*Z≤∫ x,tf x)
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf (-τ) y)):
    τ≤tfChemicalNegativeConst M χ*Z^((4:ℝ)/3):=by
  let C:=tfWeylCoeff*(2*unitVolume*M)
  have hC:0<C:=by dsimp [C];exact mul_pos tf_weyl_coeff_pos (mul_pos (mul_pos (by norm_num) unitVolume_pos) (Nat.cast_pos.mpr hM))
  have hp:χ*Z≤C*Z^((3:ℝ)/2)*(Z/τ)^((3:ℝ)/2):=hMass.trans (tf_negative_chemical_mass hM R α tf hZ hτ ha hTot hn hI hEuler)
  rw [Real.div_rpow hZ.le hτ.le] at hp
  have htp:0<τ^((3:ℝ)/2):=Real.rpow_pos_of_pos hτ _
  have hM1:χ*Z*τ^((3:ℝ)/2)≤C*Z^((3:ℝ)/2)*Z^((3:ℝ)/2):=by
    have H:=mul_le_mul_of_nonneg_right hp htp.le
    rw [mul_assoc (C*Z^((3:ℝ)/2)),div_mul_cancel₀ _ htp.ne'] at H
    exact H
  rw [mul_assoc C,←Real.rpow_add hZ,show (3:ℝ)/2+3/2=3 by norm_num,Real.rpow_ofNat] at hM1
  have h2:χ*τ^((3:ℝ)/2)≤C*Z^2:=by
    apply le_of_mul_le_mul_right _ hZ
    nlinarith only [hM1]
  have h3:τ^((3:ℝ)/2)≤(C/χ)*Z^((2:ℝ)):=by
    rw [Real.rpow_ofNat]
    rw [show (C/χ)*Z^2=C*Z^2/χ by ring]
    exact (le_div_iff₀ hχ).mpr (by nlinarith only [h2])
  have h4:=Real.rpow_le_rpow (Real.rpow_nonneg hτ.le _) h3 (by norm_num:0≤(2:ℝ)/3)
  rw [←Real.rpow_mul hτ.le,show (3:ℝ)/2*(2/3)=1 by norm_num,Real.rpow_one,
    Real.mul_rpow (div_nonneg hC.le hχ.le) (Real.rpow_nonneg hZ.le _),
    ←Real.rpow_mul hZ.le,show (2:ℝ)*(2/3)=4/3 by ring] at h4
  exact h4

end
end ScottKinetic
#print axioms ScottKinetic.tf_no_positive_uniform_density
#print axioms ScottKinetic.tf_chemical_upper
#print axioms ScottKinetic.tf_chemical_negative_bound
