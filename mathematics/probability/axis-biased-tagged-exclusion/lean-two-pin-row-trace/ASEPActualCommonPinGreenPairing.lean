import ASEPActualCommonPinDriftMultiplier
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def parentGreenLog {m:ℕ} (z:FreeTupleTorus m):ℝ:=Real.log (2+((m+1:ℕ):ℝ)/freeTupleSymbol z)
theorem parentGreenLog_pos {m:ℕ} (z:FreeTupleTorus m):0<parentGreenLog z:=by
  unfold parentGreenLog
  apply Real.log_pos
  have h:0≤((m+1:ℕ):ℝ)/freeTupleSymbol z:=by unfold freeTupleSymbol;positivity
  linarith
theorem parentFreeSymbol_continuous (m:ℕ):Continuous (fun z:FreeTupleTorus m=>freeTupleSymbol z):=by
  unfold freeTupleSymbol
  exact continuous_finset_sum _ (fun i _=>(((fourier 1:C(UnitAddCircle,ℂ)).continuous.comp (continuous_apply i)).sub continuous_const).norm.pow 2)
theorem parentGreenLog_measurable (m:ℕ):Measurable (parentGreenLog (m:=m)):=
  (measurable_const.add (measurable_const.div (parentFreeSymbol_continuous m).measurable)).log
theorem parentGreenScale_measurable (m:ℕ):Measurable (parentGreenScale (m:=m)):=
  Measurable.ite (measurableSet_lt measurable_const (parentFreeSymbol_continuous m).measurable) ((parentGreenLog_measurable m).pow_const 2).inv measurable_const

def driftPhysicalContinuous (ρ:ℝ) (v:Fin 2→ℝ):C(UnitTorus2,ℂ):=
  ⟨fun p=>Complex.I*(↑(ρ*∑ j:Fin 2,v j*Real.sin (actualPrincipalCoord (p j))):ℂ),
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_finset_sum _ fun j _=>continuous_const.mul (principalSin_continuous.comp (continuous_apply j)))))⟩
def parentDriftLp (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (f:FreeTupleL2 m):FreeTupleL2 m:=
  continuousMultiplier volume freeTotalMomentum (freeTotalMomentum_continuous m) (driftPhysicalContinuous ρ v) f

theorem parentDriftLp_ae (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (f:FreeTupleL2 m):
    (parentDriftLp m ρ v f:FreeTupleTorus m→ℂ)=ᵐ[volume] fun z=>Complex.I*(↑(parentDriftMultiplier ρ v z):ℂ)*f z:=
  continuousMultiplier_ae volume freeTotalMomentum (freeTotalMomentum_continuous m) _ f

theorem actualCommonPinGreenPairing (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (f:FreeTupleL2 m) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let G:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg))
    ENNReal.ofReal (‖inner ℂ G (parentDriftLp m ρ v f)‖^2)≤
      (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*(parentGreenLog z)^2*‖f z‖^2))*
       (((m+1:ℕ):ℝ≥0∞)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)):=by
  intro G
  let A:=fun z:FreeTupleTorus m=>ENNReal.ofReal (|parentDriftMultiplier ρ v z| *parentGreenLog z*‖f z‖)
  let B:=fun z:FreeTupleTorus m=>ENNReal.ofReal (√(parentGreenScale z)*‖G z‖)
  have hA:AEMeasurable A volume:=(((parentDriftMultiplier_continuous m ρ v).abs.aemeasurable.mul (parentGreenLog_measurable m).aemeasurable).mul
    (Lp.memLp f).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hB:AEMeasurable B volume:=((parentGreenScale_measurable m).aemeasurable.sqrt.mul (Lp.memLp G).aestronglyMeasurable.aemeasurable.norm).ennreal_ofReal
  have hCS:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure (FreeTupleTorus m))
    (by norm_num [Real.holderConjugate_iff]:Real.HolderConjugate 2 2) hA hB
  have hAA(z:FreeTupleTorus m):A z^(2:ℝ)=ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*(parentGreenLog z)^2*‖f z‖^2):=by
    unfold A
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (mul_nonneg (mul_nonneg (abs_nonneg _) (parentGreenLog_pos z).le) (norm_nonneg _)),mul_pow,mul_pow,sq_abs]
  have hBB(z:FreeTupleTorus m):B z^(2:ℝ)=ENNReal.ofReal (parentGreenScale z*‖G z‖^2):=by
    unfold B
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (parentGreenScale_nonneg z)]
  simp_rw [hAA,hBB] at hCS
  have hnorm:=ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (μ:=volume)
    (fun z:FreeTupleTorus m=>inner ℂ (G z) (parentDriftLp m ρ v f z)))
  rw [←L2.inner_def,ofReal_integral_norm_eq_lintegral_enorm (L2.integrable_inner G _)] at hnorm
  have hle:(∫⁻ z:FreeTupleTorus m,‖inner ℂ (G z) (parentDriftLp m ρ v f z)‖ₑ)≤∫⁻ z:FreeTupleTorus m,(A*B) z:=by
    apply lintegral_mono_ae
    filter_upwards [parentDriftLp_ae m ρ v f] with z hz
    rw [←ofReal_norm,RCLike.inner_apply,norm_mul,Complex.norm_conj,hz,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,Pi.mul_apply]
    unfold A B
    by_cases h:0<freeTupleSymbol z
    · rw [←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (parentGreenLog_pos z).le) (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hL:=parentGreenLog_pos z
      have hS:√(parentGreenScale z)=(parentGreenLog z)⁻¹:=by
        unfold parentGreenScale
        rw [if_pos h]
        change √((parentGreenLog z)^2)⁻¹=(parentGreenLog z)⁻¹
        rw [Real.sqrt_inv,Real.sqrt_sq hL.le]
      rw [hS]
      calc
        _=|parentDriftMultiplier ρ v z| *‖f z‖*‖G z‖:=rfl
        _=(|parentDriftMultiplier ρ v z| *parentGreenLog z*‖f z‖)*((parentGreenLog z)⁻¹*‖G z‖):=by
          rw [show (|parentDriftMultiplier ρ v z| *parentGreenLog z*‖f z‖)*((parentGreenLog z)⁻¹*‖G z‖)=
            |parentDriftMultiplier ρ v z| *‖f z‖*‖G z‖*(parentGreenLog z*(parentGreenLog z)⁻¹) by ring,mul_inv_cancel₀ hL.ne',mul_one]
        _≤_:=le_rfl
    · rw [parentDriftMultiplier_zero m ρ v z h];simp
  have h:=ENNReal.rpow_le_rpow (hnorm.trans (hle.trans hCS)) (by norm_num:0≤(2:ℝ))
  rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(2:ℝ)),←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
  norm_num at h
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact h.trans (mul_le_mul_left' (actualPinGreenWeightedIntegral m a g hg hE) _)

#print axioms actualCommonPinGreenPairing
end
end ASEPTwoPin
