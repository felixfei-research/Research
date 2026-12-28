import ASEPActualFullFiberGap
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

theorem actualPhysical_monomial_axis0 (K:ℝ×ℝ):
    mFourier (jointIndex 1 0) (realToUnitTorus K)=Complex.exp ((K.1:ℂ)*Complex.I):=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,Fin.prod_univ_two]
  change fourier 1 (realToUnitTorus K 0)*fourier 0 (realToUnitTorus K 1)=_
  rw [fourier_zero]
  simp only [mul_one]
  rw [←unitToMomentum_fourier]
  change fourier 1 (unitToMomentum (unitToMomentum.symm (K.1:MomentumCircle)))=_
  rw [Homeomorph.apply_symm_apply,fourier_coe_apply]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

theorem actualPhysical_monomial_axis1 (K:ℝ×ℝ):
    mFourier (jointIndex 0 1) (realToUnitTorus K)=Complex.exp ((K.2:ℂ)*Complex.I):=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,Fin.prod_univ_two]
  change fourier 0 (realToUnitTorus K 0)*fourier 1 (realToUnitTorus K 1)=_
  rw [fourier_zero]
  simp only [one_mul]
  rw [←unitToMomentum_fourier]
  change fourier 1 (unitToMomentum (unitToMomentum.symm (K.2:MomentumCircle)))=_
  rw [Homeomorph.apply_symm_apply,fourier_coe_apply]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

theorem phaseDifference_sq (x:ℝ):
    ‖Complex.exp ((x:ℂ)*Complex.I)-1‖^2=2*(1-Real.cos x):=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem actualPhysicalFiberSymbolGap (n:ℕ) (hn:0<n) (K:ℝ×ℝ) (u:JointDegreeRep n→ℂ):
    ENNReal.ofReal (2*(1-Real.cos K.1)+2*(1-Real.cos K.2))*
      (∑' A:JointDegreeRep n,ENNReal.ofReal (‖u A‖^2))≤
      2*(n:ℝ≥0∞)*actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u):=by
  have h:=actualPhysicalTwoAxisFiberGap n hn (realToUnitTorus K) u
  rw [actualPhysical_monomial_axis0,actualPhysical_monomial_axis1,phaseDifference_sq,phaseDifference_sq,←ENNReal.ofReal_add (by linarith [Real.cos_le_one K.1]) (by linarith [Real.cos_le_one K.2])] at h
  exact h

#print axioms actualPhysicalFiberSymbolGap
end
end ASEPTwoPin
