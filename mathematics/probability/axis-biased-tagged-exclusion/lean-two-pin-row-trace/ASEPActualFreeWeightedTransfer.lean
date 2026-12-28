import ASEPActualFreeWeightedPhysical
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualFreeAxisDiffNorm {n:ℕ} (i:FreeTupleIndex n) (u:FreeTupleSequence n):
    (fun z:FreeTupleTorus n=>‖freeTupleSpectrum (freePhysicalAxisDiff i u) z‖^2)=ᵐ[volume]
      fun z=>‖fourier 1 (z i)-1‖^2*‖freeTupleSpectrum u z‖^2:=by
  have h:freePhysicalAxisDiff i u= -(freeTupleShift (Pi.single i 1) u-u):=by unfold freePhysicalAxisDiff;abel
  rw [h]
  unfold freeTupleSpectrum at *
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (freeTupleSpectrum (freeTupleShift (Pi.single i 1) u-u)),
    freeTupleDifferenceSpectrum (Pi.single i 1) u] with z h1 h2
  change ‖(-freeTupleSpectrum (freeTupleShift (Pi.single i 1) u-u)) z‖^2=_
  rw [h1,Pi.neg_apply,norm_neg,h2,norm_mul,mul_pow,mFourier_single]
  rfl

theorem actualFreeWeightedAxisIntegral (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (i:FreeTupleIndex n) (f:C(UnitTorus2,ℂ)):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*
       (‖fourier 1 (z i)-1‖^2*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2)))=
      ∫⁻ z:UnitTorus2,∑' r:FreeAxisRep (negativeFreeAxis i),
        ENNReal.ofReal (‖f z‖^2)*actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z)
          (freeAxisActualAnchor (negativeFreeAxis i) r):=by
  let u:=actualFreeTupleSeq n g hg
  have h:=freeWeightedAxisOrbitIntegral (negativeFreeAxis i) (freePhysicalAxisDiff i u) f
  have hleft:(∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*
       (‖fourier 1 (z i)-1‖^2*‖freeTupleSpectrum u z‖^2)))=
       ∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum (freePhysicalAxisDiff i u) z‖^2):=by
    apply lintegral_congr_ae
    filter_upwards [actualFreeAxisDiffNorm i u] with z hz
    rw [hz]
  rw [hleft,h]
  dsimp [u] at *
  simp_rw [actualFreeOrbitGradient n hn g hg i]
  letI:Countable (FreeAxisRep (negativeFreeAxis i)):=Function.Injective.countable (f:=fun r:FreeAxisRep (negativeFreeAxis i)=>r.val) Subtype.val_injective
  have he:∀ r:FreeAxisRep (negativeFreeAxis i), (fun z:UnitTorus2=>ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum
      (actualTupleMoveLineSeq n hn g hg (freeAxisActualAnchor (negativeFreeAxis i) r)) z‖^2))=ᵐ[volume]
      fun z=>ENNReal.ofReal (‖f z‖^2)*actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) (freeAxisActualAnchor (negativeFreeAxis i) r):=by
    intro r
    filter_upwards [actualTupleMoveLineSpectrum n hn g hg (freeAxisActualAnchor (negativeFreeAxis i) r)] with z hz
    unfold actualTupleMoveMass
    rw [hz,ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_tsum (fun r=>(orbitWeightedNormIntegral _ f).1),lintegral_tsum (fun r=> ((orbitWeightedNormIntegral _ f).1).congr (he r))]
  apply tsum_congr;intro r
  exact lintegral_congr_ae (he r)

theorem actualFreeWeightedTransfer (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (f:C(UnitTorus2,ℂ)):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*
         freeTupleSymbol z*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2))≤
     ∫⁻ z:UnitTorus2,ENNReal.ofReal (‖f z‖^2)*(∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m):=by
  classical
  have he (z:FreeTupleTorus n):ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*freeTupleSymbol z*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2)=
      ∑ i:FreeTupleIndex n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*(‖fourier 1 (z i)-1‖^2*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2)):=by
    unfold freeTupleSymbol
    rw [Finset.mul_sum,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i hi;rw [mul_assoc]
    · intro i hi;positivity
  simp_rw [he]
  rw [lintegral_finset_sum']
  · simp_rw [actualFreeWeightedAxisIntegral n hn g hg]
    rw [←lintegral_finset_sum']
    · apply lintegral_mono;intro z
      change (∑ i:FreeTupleIndex n,∑' r:FreeAxisRep (negativeFreeAxis i), ENNReal.ofReal (‖f z‖^2)*actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) (freeAxisActualAnchor (negativeFreeAxis i) r))≤ENNReal.ofReal (‖f z‖^2)*(∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m)
      rw [←ENNReal.tsum_mul_left]
      have hs:(∑ i:FreeTupleIndex n,∑' r:FreeAxisRep (negativeFreeAxis i),
        ENNReal.ofReal (‖f z‖^2)*actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z)
          (freeAxisActualAnchor (negativeFreeAxis i) r))=
        ∑' a:Σ i:FreeTupleIndex n,FreeAxisRep (negativeFreeAxis i),
          ENNReal.ofReal (‖f z‖^2)*actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z)
          (freeAxisActualAnchor (negativeFreeAxis a.1) a.2):=by
        rw [ENNReal.tsum_sigma (f:=fun i r=>ENNReal.ofReal (‖f z‖^2)*actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z)
          (freeAxisActualAnchor (negativeFreeAxis i) r)),tsum_fintype]
      rw [hs]
      exact ENNReal.tsum_comp_le_tsum_of_injective (freeAxisActualAnchor_inj n) _
    · intro i hi
      letI:Countable (FreeAxisRep (negativeFreeAxis i)):=Function.Injective.countable (f:=fun r:FreeAxisRep (negativeFreeAxis i)=>r.val) Subtype.val_injective
      exact AEMeasurable.ennreal_tsum (fun r=> (f.continuous.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal.mul
         (actualTupleMoveSpectrumMass n hn g hg _).1)
  · intro i hi
    exact ((f.continuous.comp (freeTotalMomentum_continuous n)).aemeasurable.norm.pow aemeasurable_const).mul
      ((((fourier 1:C(UnitAddCircle,ℂ)).continuous.comp (continuous_apply i)).aemeasurable.sub aemeasurable_const).norm.pow aemeasurable_const |>.mul
      (((Lp.memLp (freeTupleSpectrum (actualFreeTupleSeq n g hg))).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const))) |>.ennreal_ofReal

#print axioms actualFreeWeightedTransfer
end
end ASEPTwoPin
