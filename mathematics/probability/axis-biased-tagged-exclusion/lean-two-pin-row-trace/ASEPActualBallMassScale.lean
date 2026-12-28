import ASEPActualHorizontalFullShiftEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualL2_scale (c:ℂ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    Summable fun B=>‖c*f B‖^2:=by
  simp_rw [norm_mul,mul_pow]
  exact hf.mul_left _

theorem actualFreeTupleSeq_scale (n:ℕ) (c:ℂ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    actualFreeTupleSeq n (fun B=>c*f B) (actualL2_scale c f hf)=c • actualFreeTupleSeq n f hf:=by
  apply lp.ext;funext k
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change tupleZeroExtension (fun B=>c*f B) (freeTupleIndexEquiv n k)=c*tupleZeroExtension f (freeTupleIndexEquiv n k)
  unfold tupleZeroExtension
  split_ifs <;> ring

theorem actualProjectedBallMassScale (n:ℕ) (hn:0<n) (δ:ℝ) (c:ℂ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ (fun B=>c*f B) (actualL2_scale c f hf))=
      ENNReal.ofReal (‖c‖^2)*homogeneousSqMass n (actualPhysicalBallProjection n hn δ f hf):=by
  let F:=freeTupleSpectrum (actualFreeTupleSeq n f hf)
  let H:=freeTupleSpectrum (actualFreeTupleSeq n (fun B=>c*f B) (actualL2_scale c f hf))
  have hH:H=c • F:=by unfold H F freeTupleSpectrum;rw [actualFreeTupleSeq_scale,map_smul]
  rw [←actualFreeSpectrumMass n _ (actualPhysicalBallL2 n hn δ _ (actualL2_scale c f hf)),
    ←actualFreeSpectrumMass n _ (actualPhysicalBallL2 n hn δ f hf),←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr_ae
  filter_upwards [actualFreeBallExactMultiplier n hn δ (fun B=>c*f B) (actualL2_scale c f hf),actualFreeBallExactMultiplier n hn δ f hf,Lp.coeFn_smul c F] with z h1 h2 hs
  rw [h1,h2]
  split_ifs
  · change ENNReal.ofReal (‖H z‖^2)=ENNReal.ofReal (‖c‖^2)*ENNReal.ofReal (‖F z‖^2)
    rw [hH,hs,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  · simp

#print axioms actualFreeTupleSeq_scale
#print axioms actualProjectedBallMassScale
end
end ASEPTwoPin
