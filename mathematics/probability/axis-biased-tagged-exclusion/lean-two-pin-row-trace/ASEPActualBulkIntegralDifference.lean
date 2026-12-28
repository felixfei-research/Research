import ASEPActualBulkCutoffFiberScale
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualIntegralCountableDifference {ι:Type*} [Countable ι] (P Q:ι→UnitTorus2→ℂ)
    (hp:∀i,AEStronglyMeasurable (P i) volume) (hq:∀i,AEStronglyMeasurable (Q i) volume)
    (hpfin:(∑'i,∫⁻z:UnitTorus2,‖P i z‖ₑ)≠⊤) (hqfin:(∑'i,∫⁻z:UnitTorus2,‖Q i z‖ₑ)≠⊤):
    (∫z:UnitTorus2,∑'i,P i z)-(∫z:UnitTorus2,∑'i,Q i z)=
      ∫z:UnitTorus2,(∑'i,P i z)-(∑'i,Q i z):=by
  have hPi:∀i,Integrable (P i) volume:=fun i=>⟨hp i,(hasFiniteIntegral_iff_enorm).2 (lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hpfin (ENNReal.le_tsum i)))⟩
  have hQi:∀i,Integrable (Q i) volume:=fun i=>⟨hq i,(hasFiniteIntegral_iff_enorm).2 (lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hqfin (ENNReal.le_tsum i)))⟩
  have hPs:Summable fun i=>∫z:UnitTorus2,P i z:=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (ENNReal.summable_toReal hpfin)
    intro i
    exact (norm_integral_le_lintegral_norm (P i)).trans_eq (by simp_rw [ofReal_norm])
  have hQs:Summable fun i=>∫z:UnitTorus2,Q i z:=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (ENNReal.summable_toReal hqfin)
    intro i
    exact (norm_integral_le_lintegral_norm (Q i)).trans_eq (by simp_rw [ofReal_norm])
  have hDiff:(∑'i,∫⁻z:UnitTorus2,‖P i z-Q i z‖ₑ)≠⊤:=by
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hpfin,hqfin⟩)
    rw [←ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [←lintegral_add_left' (hp i).aemeasurable.enorm]
    apply lintegral_mono
    intro z
    simp_rw [←ofReal_norm]
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
  have hpAE:∀ᵐ z:UnitTorus2 ∂volume,Summable (fun i=>P i z):=by
    have hfin:∀ᵐ z:UnitTorus2 ∂volume,(∑'i,‖P i z‖ₑ)<⊤:=ae_lt_top' (AEMeasurable.ennreal_tsum (fun i=>(hp i).aemeasurable.enorm))
        (by rw [lintegral_tsum (fun i=>(hp i).aemeasurable.enorm)];exact hpfin)
    filter_upwards [hfin] with z hz
    apply Summable.of_norm
    have h:=ENNReal.summable_toReal hz.ne
    simpa only [←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] using h
  have hqAE:∀ᵐ z:UnitTorus2 ∂volume,Summable (fun i=>Q i z):=by
    have hfin:∀ᵐ z:UnitTorus2 ∂volume,(∑'i,‖Q i z‖ₑ)<⊤:=ae_lt_top' (AEMeasurable.ennreal_tsum (fun i=>(hq i).aemeasurable.enorm))
        (by rw [lintegral_tsum (fun i=>(hq i).aemeasurable.enorm)];exact hqfin)
    filter_upwards [hfin] with z hz
    apply Summable.of_norm
    have h:=ENNReal.summable_toReal hz.ne
    simpa only [←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] using h
  rw [integral_tsum hp hpfin,integral_tsum hq hqfin,←Summable.tsum_sub hPs hQs]
  have hEq:∀i,(∫z:UnitTorus2,P i z)-(∫z:UnitTorus2,Q i z)=∫z:UnitTorus2,P i z-Q i z:=fun i=>(integral_sub (hPi i) (hQi i)).symm
  simp_rw [hEq]
  rw [←integral_tsum (f:=fun i z=>P i z-Q i z) (fun i=>(hp i).sub (hq i)) hDiff]
  apply integral_congr_ae
  filter_upwards [hpAE,hqAE] with z hps hqs
  exact Summable.tsum_sub hps hqs

#print axioms actualIntegralCountableDifference
end
end ASEPTwoPin
