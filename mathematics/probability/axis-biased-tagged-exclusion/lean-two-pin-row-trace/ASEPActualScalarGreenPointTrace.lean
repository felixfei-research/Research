import ASEPActualScalarGreenLayercake
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointInverseCoeff (u:JointOrbitSeq) (p:Fin 2→ℤ):
    u p=∫ z:UnitTorus2,mFourier (-p) z*jointMomentumSpectrum u z:=by
  have h:=congrArg (fun u:JointOrbitSeq=>u p) (jointSpectrumToOrbit_inverse u)
  change mFourierBasis.repr (jointMomentumSpectrum u) p=u p at h
  rw [mFourierBasis_repr,mFourierCoeff] at h
  simpa [smul_eq_mul] using h.symm

theorem actualWeightedSymbol_integrable (lam:ℝ) (u:JointOrbitSeq):
    Integrable (fun z:UnitTorus2=>(lam+scalarTorusSymbol z)*‖jointMomentumSpectrum u z‖^2) volume:=by
  have hI:Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum u z‖^(2:ℝ≥0∞).toReal) volume:=
    (Lp.memLp (jointMomentumSpectrum u)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hI':Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum u z‖^2) volume:=by simpa using hI
  unfold scalarTorusSymbol
  simp_rw [add_mul]
  exact (hI'.const_mul lam).add ((scalarAxis_integrable _ u).add (scalarAxis_integrable _ u))

theorem actualGreenPointTrace (lam:ℝ) (hlam:0<lam) (u:JointOrbitSeq) (p:Fin 2→ℤ):
    ‖u p‖^2≤(1+Real.log (max 1 lam⁻¹))*
      (∫ z:UnitTorus2,(lam+scalarTorusSymbol z)*‖jointMomentumSpectrum u z‖^2):=by
  let a:=jointMomentumSpectrum u
  let w:=fun z:UnitTorus2=>lam+scalarTorusSymbol z
  have hw:∀ z,0<w z:=fun z=>add_pos_of_pos_of_nonneg hlam (scalarTorusSymbol_nonneg z)
  let A:=fun z:UnitTorus2=>√(w z)*‖a z‖
  let B:=fun z:UnitTorus2=>(√(w z))⁻¹
  have hwc:Continuous (fun z:UnitTorus2=>√(w z)):=(continuous_const.add scalarTorusSymbol_continuous).sqrt
  have hA:MemLp A 2 volume:=by
    apply (memLp_two_iff_integrable_sq ((hwc.aestronglyMeasurable).mul (Lp.memLp a).aestronglyMeasurable.norm)).2
    have he:∀ z:UnitTorus2,(A z)^2=w z*‖a z‖^2:=by intro z;unfold A;rw [mul_pow,Real.sq_sqrt (hw z).le]
    change Integrable (fun z=>A z ^2) volume
    simp_rw [he]
    exact actualWeightedSymbol_integrable lam u
  have hB:MemLp B 2 volume:=by
    apply (memLp_two_iff_integrable_sq ((hwc.inv₀ (fun z=>(Real.sqrt_ne_zero').2 (hw z))).aestronglyMeasurable)).2
    have he:∀ z:UnitTorus2,(B z)^2=actualGreenKernel lam z:=by
      intro z;unfold B actualGreenKernel;rw [inv_pow,Real.sq_sqrt (hw z).le]
    change Integrable (fun z=>B z ^2) volume
    simp_rw [he]
    exact actualGreenKernel_integrable lam hlam
  have h2:Real.HolderConjugate (2:ℝ) 2:=by norm_num [Real.holderConjugate_iff]
  have hA0:∀ z,0≤A z:=by intro z;unfold A;positivity
  have hB0:∀ z,0≤B z:=by intro z;unfold B;positivity
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg h2 (Eventually.of_forall hA0) (Eventually.of_forall hB0)
    (by simpa using hA) (by simpa using hB)
  have hAB:∀ z:UnitTorus2,A z*B z=‖a z‖:=by
    intro z;unfold A B
    rw [mul_comm (√(w z)) _,mul_assoc,mul_inv_cancel₀ ((Real.sqrt_ne_zero').2 (hw z)),mul_one]
  have hAsq:∀ z:UnitTorus2,(A z)^2=w z*‖a z‖^2:=by intro z;unfold A;rw [mul_pow,Real.sq_sqrt (hw z).le]
  have hBsq:∀ z:UnitTorus2,(B z)^2=actualGreenKernel lam z:=by intro z;unfold B actualGreenKernel;rw [inv_pow,Real.sq_sqrt (hw z).le]
  norm_num at h
  simp_rw [hAB,hAsq,hBsq] at h
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  have Hnorm:=norm_integral_le_integral_norm (μ:=(volume:Measure UnitTorus2)) (fun z:UnitTorus2=>mFourier (-p) z*a z)
  simp only [norm_mul,mFourier_point_norm,one_mul] at Hnorm
  rw [←actualJointInverseCoeff] at Hnorm
  have hC:=Hnorm.trans h
  have hW0:0≤∫ z:UnitTorus2,w z*‖a z‖^2:=integral_nonneg (fun z=>mul_nonneg (hw z).le (sq_nonneg _))
  have hG0:0≤∫ z:UnitTorus2,actualGreenKernel lam z:=integral_nonneg (actualGreenKernel_nonneg lam hlam)
  have hh:= (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hC
  rw [mul_pow,Real.sq_sqrt hW0,Real.sq_sqrt hG0,mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (actualScalarGreenLogBound lam hlam) hW0)

#print axioms actualGreenPointTrace
end
end ASEPTwoPin
