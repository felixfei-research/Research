import BaurDiskSmoothCore

/-! Actual finite sums of regular signed disk modes. Physical mass
and Cartesian magnetic form diagonalize on every finite injectively
labelled set, with genuine L² cross integrability and actual
differential linearity for the smooth mode functions. -/
set_option maxHeartbeats 9000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators ComplexConjugate
namespace BaurAnnulus
variable {ι:Type*} [Fintype ι]

def actualDiskFiniteMode (B:ℝ) (label:ι→ℤ) (v:ι→ℝ→ℂ) (z:ℂ):ℂ:=
  ∑ i,actualDiskPhysicalMode B (label i) (v i) z
def actualDiskFiniteMass (B:ℝ) (label:ι→ℤ) (v:ι→ℝ→ℂ):ℝ:=
  ∫ z,‖actualDiskFiniteMode B label v z‖^2 ∂actualDiskMeasure B
def actualDiskFiniteEnergy (B:ℝ) (label:ι→ℤ) (v:ι→ℝ→ℂ):ℝ:=
  ∫ z,actualMagneticEnergyDensity B (actualDiskFiniteMode B label v) z ∂actualDiskMeasure B

theorem actual_disk_mode_mass_cross_diagonal [DecidableEq ι] (B:ℝ) (label:ι→ℤ)
    (hl:Function.Injective label) (v:ι→ℝ→ℂ) (i j:ι):
    (∫ z,(starRingEnd ℂ) (actualDiskPhysicalMode B (label i) (v i) z)*
      actualDiskPhysicalMode B (label j) (v j) z ∂actualDiskMeasure B)=
      if i=j then (actualDiskModeMass B (label i) (v i):ℂ) else 0:=by
  by_cases h:i=j
  · subst j
    simp only [if_true,Complex.conj_mul',←Complex.ofReal_pow]
    rw [_root_.integral_complex_ofReal]
    rfl
  · rw [if_neg h]
    exact actual_disk_mass_cross_orthogonal B (label i) (label j) (fun he=>h (hl he)) (v i) (v j)

theorem actual_disk_mode_magnetic_cross_diagonal [DecidableEq ι] (B:ℝ) (label:ι→ℤ)
    (hl:Function.Injective label) (v:ι→ℝ→ℂ) (hv:∀ i,ActualDiskComplexCore (v i)) (i j:ι):
    (∫ z,actualMagneticCross B (actualDiskPhysicalMode B (label i) (v i))
      (actualDiskPhysicalMode B (label j) (v j)) z ∂actualDiskMeasure B)=
      if i=j then (actualDiskModeEnergy B (label i) (v i):ℂ) else 0:=by
  by_cases h:i=j
  · subst j
    simp only [if_true,actual_magnetic_self]
    rw [_root_.integral_complex_ofReal]
    rfl
  · rw [if_neg h]
    exact actual_disk_magnetic_cross_orthogonal B (label i) (label j) (fun he=>h (hl he)) (v i) (v j)
      ((hv i).1.of_le (by norm_num)) ((hv j).1.of_le (by norm_num))

theorem actual_disk_finite_mass_diagonal (B:ℝ) (hB:0<B) (label:ι→ℤ)
    (hl:Function.Injective label) (v:ι→ℝ→ℂ) (hv:∀ i,ActualDiskComplexCore (v i)):
    actualDiskFiniteMass B label v=∑ i,actualDiskModeMass B (label i) (v i):=by
  classical
  let f(i:ι):ℂ→ℂ:=actualDiskPhysicalMode B (label i) (v i)
  have h:=actual_integral_weighted_cross_sum (fun _ : ι=>(1:ℂ)) f
    (fun i=>actual_disk_mode_memLp B hB (label i) (v i) (hv i))
  simp_rw [map_one,one_mul] at h
  simp_rw [show ∀ i j:ι,(∫ z,(starRingEnd ℂ) (f i z)*f j z ∂actualDiskMeasure B)=
    if i=j then (actualDiskModeMass B (label i) (v i):ℂ) else 0 from
      fun i j=>actual_disk_mode_mass_cross_diagonal B label hl v i j] at h
  have hsum:(∑ i:ι,∑ j:ι,if i=j then (actualDiskModeMass B (label i) (v i):ℂ) else 0)=
      ((∑ i,actualDiskModeMass B (label i) (v i):ℝ):ℂ):=by
    simpa using actual_weighted_diagonal_sum (fun _ : ι=>(1:ℂ)) (fun i=>actualDiskModeMass B (label i) (v i))
  rw [hsum] at h
  simp_rw [Complex.conj_mul',←Complex.ofReal_pow] at h
  change (∫ z,((‖actualDiskFiniteMode B label v z‖^2:ℝ):ℂ) ∂actualDiskMeasure B)=_ at h
  rw [_root_.integral_complex_ofReal] at h
  exact_mod_cast h

theorem actual_disk_finite_magnetic_linear (B:ℝ) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)) (z q:ℂ):
    actualMagneticDirectional B (actualDiskFiniteMode B label v) z q=
      ∑ i,actualMagneticDirectional B (actualDiskPhysicalMode B (label i) (v i)) z q:=by
  classical
  have hd:∀ i,DifferentiableAt ℝ (actualDiskPhysicalMode B (label i) (v i)) z:=
    fun i=>(actual_disk_mode_contDiff B (label i) (v i) (hv i).1).differentiable (by norm_num) z
  have hD:fderiv ℝ (actualDiskFiniteMode B label v) z=
      ∑ i,fderiv ℝ (actualDiskPhysicalMode B (label i) (v i)) z:=by
    unfold actualDiskFiniteMode
    exact fderiv_fun_sum (fun i _=>hd i)
  unfold actualMagneticDirectional
  rw [hD,ContinuousLinearMap.sum_apply]
  simp only [actualDiskFiniteMode,Finset.mul_sum,Finset.sum_add_distrib]

theorem actual_disk_finite_energy_diagonal (B:ℝ) (hB:0<B) (label:ι→ℤ)
    (hl:Function.Injective label) (v:ι→ℝ→ℂ) (hv:∀ i,ActualDiskComplexCore (v i)):
    actualDiskFiniteEnergy B label v=∑ i,actualDiskModeEnergy B (label i) (v i):=by
  classical
  let μ:=actualDiskMeasure B
  let f(i:ι)(z:ℂ):ℂ:=actualMagneticDirectional B (actualDiskPhysicalMode B (label i) (v i)) z 1
  let g(i:ι)(z:ℂ):ℂ:=actualMagneticDirectional B (actualDiskPhysicalMode B (label i) (v i)) z Complex.I
  have hf:∀ i,MemLp (f i) 2 μ:=fun i=>actual_disk_magnetic_memLp B hB (label i) (v i) (hv i) 1
  have hg:∀ i,MemLp (g i) 2 μ:=fun i=>actual_disk_magnetic_memLp B hB (label i) (v i) (hv i) Complex.I
  have hF:MemLp (fun z=>∑ i,f i z) 2 μ:=memLp_finset_sum _ (fun i _=>hf i)
  have hG:MemLp (fun z=>∑ i,g i z) 2 μ:=memLp_finset_sum _ (fun i _=>hg i)
  have hI1:=actual_complex_cross_integrable hF hF
  have hI2:=actual_complex_cross_integrable hG hG
  have hEq:(fun z=>actualMagneticCross B (actualDiskFiniteMode B label v) (actualDiskFiniteMode B label v) z)=
      (fun z=>(starRingEnd ℂ) (∑ i,f i z)*(∑ j,f j z)+
        (starRingEnd ℂ) (∑ i,g i z)*(∑ j,g j z)):=by
    funext z
    unfold actualMagneticCross
    rw [actual_disk_finite_magnetic_linear B label v hv z 1,
        actual_disk_finite_magnetic_linear B label v hv z Complex.I]
  have hsumF:=actual_integral_weighted_cross_sum (fun _ : ι=>(1:ℂ)) f hf
  have hsumG:=actual_integral_weighted_cross_sum (fun _ : ι=>(1:ℂ)) g hg
  simp only [one_mul,map_one] at hsumF hsumG
  have hs:(∫ z,actualMagneticCross B (actualDiskFiniteMode B label v) (actualDiskFiniteMode B label v) z ∂μ)=
      ((∑ i,actualDiskModeEnergy B (label i) (v i):ℝ):ℂ):=by
    rw [hEq,integral_add hI1 hI2,hsumF,hsumG,←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←integral_add
      (actual_complex_cross_integrable (hf _) (hf _))
      (actual_complex_cross_integrable (hg _) (hg _))]
    change (∑ i,∑ j,(∫ z,actualMagneticCross B (actualDiskPhysicalMode B (label i) (v i))
      (actualDiskPhysicalMode B (label j) (v j)) z ∂μ))=_
    have hh:(∑ i:ι,∑ j:ι,if i=j then (actualDiskModeEnergy B (label i) (v i):ℂ) else 0)=
      ((∑ i,actualDiskModeEnergy B (label i) (v i):ℝ):ℂ):=by
        simpa using actual_weighted_diagonal_sum (fun _ : ι=>(1:ℂ)) (fun i=>actualDiskModeEnergy B (label i) (v i))
    rw [←hh]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [show μ=actualDiskMeasure B from rfl,actual_disk_mode_magnetic_cross_diagonal B label hl v hv i j]
  simp_rw [actual_magnetic_self] at hs
  rw [_root_.integral_complex_ofReal] at hs
  exact_mod_cast hs

theorem actual_disk_finite_constrained_lower (B:ℝ) (hB:0<B) (label:ι→ℤ)
    (hl:Function.Injective label) (v:ι→ℝ→ℂ) (hv:∀ i,ActualDiskComplexCore (v i))
    (h0:∀ i,label i=0→v i 1=0) (h1:∀ i,label i=1→v i 2=0):
    3*B*actualDiskFiniteMass B label v≤actualDiskFiniteEnergy B label v:=by
  rw [actual_disk_finite_mass_diagonal B hB label hl v hv,actual_disk_finite_energy_diagonal B hB label hl v hv,
    Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>actual_disk_all_signed_modes_constrained_lower B hB
    (label i) (v i) (hv i) (h0 i) (h1 i))

#print axioms BaurAnnulus.actual_disk_mode_mass_cross_diagonal
#print axioms BaurAnnulus.actual_disk_mode_magnetic_cross_diagonal
#print axioms BaurAnnulus.actual_disk_finite_mass_diagonal
#print axioms BaurAnnulus.actual_disk_finite_magnetic_linear
#print axioms BaurAnnulus.actual_disk_finite_energy_diagonal
#print axioms BaurAnnulus.actual_disk_finite_constrained_lower
end BaurAnnulus
