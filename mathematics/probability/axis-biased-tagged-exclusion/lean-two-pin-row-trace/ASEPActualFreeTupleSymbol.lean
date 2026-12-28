import ASEPActualFreeTotalMomentum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem freeSpectrumNormIntegral {n:ℕ} (u:FreeTupleSequence n):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖freeTupleSpectrum u z‖^2))=
      ∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖u k‖^2):=by
  have hi:Integrable (fun z:FreeTupleTorus n=>‖freeTupleSpectrum u z‖^(2:ℝ≥0∞).toReal) volume:=
    (Lp.memLp (freeTupleSpectrum u)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hi':Integrable (fun z:FreeTupleTorus n=>‖freeTupleSpectrum u z‖^2) volume:=by simpa using hi
  rw [←ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall (fun _=>sq_nonneg _))]
  have h:∫ z:FreeTupleTorus n,‖freeTupleSpectrum u z‖^2=∑' k:FreeTupleIndex n→ℤ,‖u k‖^2:=by
    rw [←(hasSum_sq_mFourierCoeff (freeTupleSpectrum u)).tsum_eq]
    apply tsum_congr;intro k
    rw [←mFourierBasis_repr,freeTupleSpectrum,LinearIsometryEquiv.apply_symm_apply]
  rw [h]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (by simpa using (lp.memℓp u).summable (by norm_num))

theorem freeTupleDifferenceSpectrum {n:ℕ} (p:FreeTupleIndex n→ℤ) (u:FreeTupleSequence n):
    (freeTupleSpectrum (freeTupleShift p u-u):FreeTupleTorus n→ℂ)=ᵐ[volume]
       fun z=>(mFourier p z-1)*freeTupleSpectrum u z:=by
  unfold freeTupleSpectrum
  rw [map_sub]
  change (freeTupleSpectrum (freeTupleShift p u)-freeTupleSpectrum u : FreeTupleL2 n)=ᵐ[volume] _
  unfold freeTupleShift freeTupleSpectrum
  rw [LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [Lp.coeFn_sub (freeSpectrumShift p (mFourierBasis.repr.symm u)) (mFourierBasis.repr.symm u),
    freeSpectrumShift_ae p (mFourierBasis.repr.symm u)] with z h1 h2
  rw [h1,Pi.sub_apply,h2]
  ring

theorem freeTupleAxisEnergy {n:ℕ} (p:FreeTupleIndex n→ℤ) (u:FreeTupleSequence n):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖mFourier p z-1‖^2*‖freeTupleSpectrum u z‖^2))=
      ∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖u (k-p)-u k‖^2):=by
  have h:=freeSpectrumNormIntegral (freeTupleShift p u-u)
  simp only [lp.coeFn_sub,Pi.sub_apply,freeTupleShift_val] at h
  rw [←h]
  apply lintegral_congr_ae
  filter_upwards [freeTupleDifferenceSpectrum p u] with z hz
  rw [hz,norm_mul,mul_pow]

def freeTupleSymbol {n:ℕ} (z:FreeTupleTorus n):ℝ:=
  ∑ i:FreeTupleIndex n,‖fourier 1 (z i)-1‖^2

theorem freeTupleSymbolEnergy {n:ℕ} (u:FreeTupleSequence n):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (freeTupleSymbol z*‖freeTupleSpectrum u z‖^2))=
      ∑ i:FreeTupleIndex n,∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖u (k-Pi.single i 1)-u k‖^2):=by
  classical
  unfold freeTupleSymbol
  simp_rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [lintegral_finset_sum']
  · apply Finset.sum_congr rfl;intro i hi
    simpa only [mFourier_single] using freeTupleAxisEnergy (Pi.single i 1) u
  · intro i hi
    exact (((fourier 1 : C(UnitAddCircle,ℂ)).continuous).comp (continuous_apply i)).aemeasurable.sub aemeasurable_const |>.norm.pow aemeasurable_const |>.mul (((Lp.memLp (freeTupleSpectrum u)).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const)) |>.ennreal_ofReal

theorem freeAxisPrincipal (z:UnitAddCircle):‖fourier 1 z-1‖^2=2*(1-Real.cos (actualPrincipalCoord z)):=by
  have h:fourier 1 z=Complex.exp ((actualPrincipalCoord z:ℂ)*Complex.I):=by
    rw [←unitToMomentum_fourier 1 z,←actualPrincipalCoord_rep z,fourier_coe_apply]
    push_cast
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [h,phaseDifference_sq]

theorem freeTupleSymbol_principal {n:ℕ} (z:FreeTupleTorus n):
    freeTupleSymbol z=∑ i:FreeTupleIndex n,2*(1-Real.cos (actualPrincipalCoord (z i))):=by
  unfold freeTupleSymbol
  simp_rw [freeAxisPrincipal]

#print axioms freeTupleAxisEnergy
#print axioms freeTupleSymbolEnergy
#print axioms freeTupleSymbol_principal
end
end ASEPTwoPin
