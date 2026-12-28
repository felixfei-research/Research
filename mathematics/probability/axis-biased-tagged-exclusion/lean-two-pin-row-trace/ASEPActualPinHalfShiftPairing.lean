import ASEPActualPinHalfShiftUnrestrictedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem parentAxisDifferenceModulus (m:ℕ) (j:Fin 2) (z:FreeTupleTorus m):
    ‖mFourier (freeDiagonalIndex (n:=m) (Pi.single j 1)) z-1‖=2*parentHalfShift j z:=by
  rw [freeDiagonalCharacter,mFourier_single]
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold parentHalfShift;positivity)).1
  rw [freeAxisPrincipal,mul_pow]
  change 2*(1-Real.cos (actualPrincipalCoord (freeTotalMomentum z j)))=2^2*|Real.sin (actualPrincipalCoord (freeTotalMomentum z j)/2)|^2
  rw [sq_abs,show actualPrincipalCoord (freeTotalMomentum z j)=2*(actualPrincipalCoord (freeTotalMomentum z j)/2) by ring,Real.cos_two_mul]
  have hh:=Real.sin_sq_add_cos_sq (actualPrincipalCoord (freeTotalMomentum z j)/2)
  ring_nf at hh ⊢
  linarith

theorem parentHalfShift_measurable (m:ℕ) (j:Fin 2):Measurable (fun z:FreeTupleTorus m=>parentHalfShift j z):=by
  have h:Measurable (fun z:FreeTupleTorus m=>‖mFourier (freeDiagonalIndex (n:=m) (Pi.single j 1)) z-1‖/2):=
    (((mFourier _).continuous.measurable.sub measurable_const).norm.div measurable_const)
  have he:(fun z:FreeTupleTorus m=>parentHalfShift j z)=(fun z:FreeTupleTorus m=>‖mFourier (freeDiagonalIndex (n:=m) (Pi.single j 1)) z-1‖/2):=by
    funext z;rw [parentAxisDifferenceModulus];ring
  rwa [←he] at h

theorem actualDiagonalShiftPairingBound (m:ℕ) (j:Fin 2) (u v:FreeTupleSequence m):
    ENNReal.ofReal (‖inner ℂ v (freeTupleShift (freeDiagonalIndex (n:=m) (Pi.single j 1)) u-u)‖^2)≤
      4*(∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (parentHalfShift j z*‖freeTupleSpectrum u z‖^2))*
        (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (parentHalfShift j z*‖freeTupleSpectrum v z‖^2)):=by
  let d:=freeTupleShift (freeDiagonalIndex (n:=m) (Pi.single j 1)) u-u
  let X:=freeTupleSpectrum u
  let Y:=freeTupleSpectrum v
  let Z:=freeTupleSpectrum d
  let A:=fun z:FreeTupleTorus m=>ENNReal.ofReal (√(parentHalfShift j z)*‖X z‖)
  let B:=fun z:FreeTupleTorus m=>ENNReal.ofReal (√(parentHalfShift j z)*‖Y z‖)
  have hs(z:FreeTupleTorus m):0≤parentHalfShift j z:=abs_nonneg _
  have hA:AEMeasurable A volume:=((parentHalfShift_measurable m j).aemeasurable.sqrt.mul (Lp.memLp X).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hB:AEMeasurable B volume:=((parentHalfShift_measurable m j).aemeasurable.sqrt.mul (Lp.memLp Y).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hAB:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure (FreeTupleTorus m))
    (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have haa(z:FreeTupleTorus m):A z^(2:ℝ)=ENNReal.ofReal (parentHalfShift j z*‖X z‖^2):=by
    unfold A;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hs z)]
  have hbb(z:FreeTupleTorus m):B z^(2:ℝ)=ENNReal.ofReal (parentHalfShift j z*‖Y z‖^2):=by
    unfold B;rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hs z)]
  simp_rw [haa,hbb] at hAB
  have hinner:inner ℂ v d=inner ℂ Y Z:=by
    unfold Y Z freeTupleSpectrum
    exact (LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm v d).symm
  have hnorm:=ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (μ:=volume) (fun z:FreeTupleTorus m=>inner ℂ (Y z) (Z z)))
  rw [←L2.inner_def,←hinner,ofReal_integral_norm_eq_lintegral_enorm (L2.integrable_inner Y Z)] at hnorm
  have hle:(∫⁻ z:FreeTupleTorus m,‖inner ℂ (Y z) (Z z)‖ₑ)≤∫⁻ z:FreeTupleTorus m,2*(A*B) z:=by
    apply lintegral_mono_ae
    filter_upwards [freeTupleDifferenceSpectrum (freeDiagonalIndex (n:=m) (Pi.single j 1)) u] with z hz
    change Z z=(mFourier (freeDiagonalIndex (n:=m) (Pi.single j 1)) z-1)*X z at hz
    rw [←ofReal_norm,RCLike.inner_apply,norm_mul,Complex.norm_conj,hz,norm_mul,parentAxisDifferenceModulus,Pi.mul_apply]
    unfold A B
    rw [←ENNReal.ofReal_mul (by positivity)]
    have he:(√(parentHalfShift j z)*‖X z‖)*(√(parentHalfShift j z)*‖Y z‖)=parentHalfShift j z*‖X z‖*‖Y z‖:=by
      calc
        _=(√(parentHalfShift j z))^2*‖X z‖*‖Y z‖:=by ring
        _=_:=by rw [Real.sq_sqrt (hs z)]
    rw [he]
    calc
      _ = ENNReal.ofReal (2*(parentHalfShift j z*‖X z‖*‖Y z‖)):=by congr 1;ring
      _ ≤ _ :=by rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))];norm_num
  rw [lintegral_const_mul' _ _ (by finiteness)] at hle
  have h:=ENNReal.rpow_le_rpow (hnorm.trans (hle.trans (mul_le_mul_left' hAB 2))) (by norm_num:0≤(2:ℝ))
  rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(2:ℝ)),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(2:ℝ)),←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
  norm_num at h
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  simpa only [mul_assoc] using h

#print axioms parentAxisDifferenceModulus
#print axioms actualDiagonalShiftPairingBound
end
end ASEPTwoPin
