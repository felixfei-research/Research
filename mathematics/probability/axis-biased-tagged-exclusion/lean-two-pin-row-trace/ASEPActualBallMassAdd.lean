import ASEPActualLowParentPinShiftNegative
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualL2_add (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖f B+g B‖^2:=by
  simpa [sub_neg_eq_add] using actualL2_sub f (fun B=>-g B) hf (by simpa using hg)

theorem actualFreeTupleSeq_add (n:ℕ) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualFreeTupleSeq n (fun B=>f B+g B) (actualL2_add f g hf hg)=actualFreeTupleSeq n f hf+actualFreeTupleSeq n g hg:=by
  apply lp.ext;funext k
  rw [lp.coeFn_add,Pi.add_apply]
  change tupleZeroExtension (fun B=>f B+g B) (freeTupleIndexEquiv n k)=
    tupleZeroExtension f (freeTupleIndexEquiv n k)+tupleZeroExtension g (freeTupleIndexEquiv n k)
  unfold tupleZeroExtension
  split_ifs <;> ring

theorem actualProjectedBallMassAdd (n:ℕ) (hn:0<n) (δ:ℝ) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ (fun B=>f B+g B) (actualL2_add f g hf hg))≤
      2*(homogeneousSqMass n (actualPhysicalBallProjection n hn δ f hf)+homogeneousSqMass n (actualPhysicalBallProjection n hn δ g hg)):=by
  let F:=freeTupleSpectrum (actualFreeTupleSeq n f hf)
  let G:=freeTupleSpectrum (actualFreeTupleSeq n g hg)
  let H:=freeTupleSpectrum (actualFreeTupleSeq n (fun B=>f B+g B) (actualL2_add f g hf hg))
  have hH:H=F+G:=by unfold H F G freeTupleSpectrum;rw [actualFreeTupleSeq_add,map_add]
  rw [←actualFreeSpectrumMass n _ (actualPhysicalBallL2 n hn δ _ (actualL2_add f g hf hg)),
    ←actualFreeSpectrumMass n _ (actualPhysicalBallL2 n hn δ f hf),
    ←actualFreeSpectrumMass n _ (actualPhysicalBallL2 n hn δ g hg)]
  have h1:AEMeasurable (fun z:FreeTupleTorus n=>ENNReal.ofReal (‖freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ f hf) (actualPhysicalBallL2 n hn δ f hf)) z‖^2)) volume:=
    ((Lp.memLp _).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal
  have h2:AEMeasurable (fun z:FreeTupleTorus n=>ENNReal.ofReal (‖freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)) z‖^2)) volume:=
    ((Lp.memLp _).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal
  rw [←lintegral_add_left' h1,←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [actualFreeBallExactMultiplier n hn δ (fun B=>f B+g B) (actualL2_add f g hf hg),actualFreeBallExactMultiplier n hn δ f hf,actualFreeBallExactMultiplier n hn δ g hg,Lp.coeFn_add F G] with z hz hz1 hz2 hsum
  rw [hz,hz1,hz2]
  split_ifs
  · change ENNReal.ofReal (‖H z‖^2)≤2*(ENNReal.ofReal (‖F z‖^2)+ENNReal.ofReal (‖G z‖^2))
    rw [hH,hsum,Pi.add_apply,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have he:ENNReal.ofReal (2*(‖F z‖^2+‖G z‖^2))=2*ENNReal.ofReal (‖F z‖^2+‖G z‖^2):=by rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    rw [←he]
    apply ENNReal.ofReal_le_ofReal
    have h:‖F z+G z‖^2≤(‖F z‖+‖G z‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le _ _)
    nlinarith [sq_nonneg (‖F z‖-‖G z‖)]
  · simp

#print axioms actualFreeTupleSeq_add
#print axioms actualProjectedBallMassAdd
end
end ASEPTwoPin
