import ScottTFMassKernel

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

/-- The negative-chemical-potential TF Euler profile is supported
by the truncated nuclear Coulomb kernels. The proof uses the
largest inverse distance, including the literal value zero at a
nuclear point; no nearest-point assumption is needed. -/
theorem tf_negative_chemical_pointwise {M:ℕ}(hM:0<M)
    (R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ){Z τ:ℝ}
    (hZ:0<Z)(hτ:0<τ)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (hn:∀ y,0≤tf y)
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf (-τ) y)):
    ∀ x,tf x≤tfWeylCoeff*Z^((3:ℝ)/2)*
      ∑ j,(tfNearKernel (Z/τ) (R j) x)^((3:ℝ)/2):=by
  classical
  intro x
  have hScreen:0≤tfScreen tf x:=integral_nonneg (fun y=>div_nonneg (hn y) dist_nonneg)
  have hB:0≤tfBarePotential R α Z x:=Finset.sum_nonneg (fun j _=>div_nonneg (mul_nonneg (ha j) hZ.le) dist_nonneg)
  have hne:(Finset.univ:Finset (Fin M)).Nonempty:=⟨⟨0,hM⟩,Finset.mem_univ _⟩
  obtain ⟨m,hm,hmax⟩:=Finset.exists_max_image Finset.univ (fun j:Fin M=>(dist x (R j))⁻¹) hne
  let v:=(dist x (R m))⁻¹
  have hv:0≤v:=inv_nonneg.mpr dist_nonneg
  have hV:tfBarePotential R α Z x≤Z*v:=by
    unfold tfBarePotential
    calc
      _≤∑ j,α j*Z*v:=Finset.sum_le_sum (fun j hj=>by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hmax j hj) (mul_nonneg (ha j) hZ.le))
      _=(∑ j,α j)*(Z*v):=by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
      _≤1*(Z*v):=mul_le_mul_of_nonneg_right hTot (mul_nonneg hZ.le hv)
      _=_:=by ring
  let u:=tfEffectivePotential R α Z tf (-τ) x
  have hu:u≤Z*v-τ:=by dsimp [u,tfEffectivePotential];linarith only [hV,hScreen]
  rw [hEuler x]
  have hSum:0≤∑ j,(tfNearKernel (Z/τ) (R j) x)^((3:ℝ)/2):=
    Finset.sum_nonneg (fun j _=>Real.rpow_nonneg (tf_near_kernel_nonneg _ _ _) _)
  by_cases hcut:Z*v≤τ
  · have hu0:u≤0:=by linarith only [hu,hcut]
    change tfWeylDensity u≤_
    unfold tfWeylDensity
    rw [max_eq_left hu0,Real.zero_rpow (by norm_num:((3:ℝ)/2)≠0),mul_zero]
    exact mul_nonneg (mul_nonneg tf_weyl_coeff_pos.le (Real.rpow_nonneg hZ.le _)) hSum
  · have hcut':τ<Z*v:=lt_of_not_ge hcut
    have hvpos:0<v:=by by_contra! H;have J:=mul_nonpos_of_nonneg_of_nonpos hZ.le H;linarith only [hcut',hτ,J]
    have hmD:0<dist x (R m):=inv_pos.mp hvpos
    have hmR:dist (R m) x<Z/τ:=by
      rw [dist_comm (R m) x]
      apply (lt_div_iff₀ hτ).mpr
      have H:=mul_lt_mul_of_pos_right hcut' hmD
      dsimp [v] at H
      rw [mul_assoc,inv_mul_cancel₀ hmD.ne',mul_one] at H
      nlinarith only [H]
    have hKer:tfNearKernel (Z/τ) (R m) x=v:=by unfold tfNearKernel;rw [if_pos hmR,dist_comm (R m) x]
    have hmaxu:max 0 u≤Z*v:=max_le (mul_nonneg hZ.le hv) (hu.trans (by linarith only [hτ]))
    have hPow:=Real.rpow_le_rpow (le_max_left 0 u) hmaxu (by norm_num:0≤(3:ℝ)/2)
    rw [Real.mul_rpow hZ.le hv,←hKer] at hPow
    have hFin:(tfNearKernel (Z/τ) (R m) x)^((3:ℝ)/2)≤
        ∑ j,(tfNearKernel (Z/τ) (R j) x)^((3:ℝ)/2):=
      Finset.single_le_sum (fun j _=>Real.rpow_nonneg (tf_near_kernel_nonneg _ _ _) _) hm
    change tfWeylDensity u≤_
    unfold tfWeylDensity
    calc
      _≤tfWeylCoeff*(Z^((3:ℝ)/2)*(tfNearKernel (Z/τ) (R m) x)^((3:ℝ)/2)):=
        mul_le_mul_of_nonneg_left hPow tf_weyl_coeff_pos.le
      _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFin (Real.rpow_nonneg hZ.le _)) tf_weyl_coeff_pos.le

/-- The actual negative chemical potential bounds the total TF
mass by the nuclear cutoff integrals, with no geometry constant. -/
theorem tf_negative_chemical_mass {M:ℕ}(hM:0<M)
    (R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ){Z τ:ℝ}
    (hZ:0<Z)(hτ:0<τ)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (hn:∀ y,0≤tf y)(hI:Integrable tf)
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf (-τ) y)):
    (∫ x,tf x)≤tfWeylCoeff*(2*unitVolume*M)*Z^((3:ℝ)/2)*(Z/τ)^((3:ℝ)/2):=by
  let r:=Z/τ
  have hr:0<r:=div_pos hZ hτ
  let F:=fun j:Fin M=>fun x:X=>(tfNearKernel r (R j) x)^((3:ℝ)/2)
  have hK:∀ j,Integrable (F j):=fun j=>(tf_mass_kernel_integral hr (R j)).1
  have hS:Integrable (fun x=>∑ j,F j x):=integrable_finset_sum _ (fun j _=>hK j)
  have hCom:=tf_negative_chemical_pointwise hM R α tf hZ hτ ha hTot hn hEuler
  let C:=tfWeylCoeff*Z^((3:ℝ)/2)
  calc
    _≤∫ x,C*(∑ j,F j x):=integral_mono hI (hS.const_mul C) hCom
    _=C*(∑ j,∫ x,F j x):=by rw [integral_const_mul,integral_finset_sum _ (fun j _=>hK j)]
    _=_:=by
      have H:∀ j,(∫ x,F j x)=2*unitVolume*r^((3:ℝ)/2):=fun j=>(tf_mass_kernel_integral hr (R j)).2
      simp_rw [H]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp [C,r]
      ring
end
end ScottKinetic
#print axioms ScottKinetic.tf_negative_chemical_pointwise
#print axioms ScottKinetic.tf_negative_chemical_mass
