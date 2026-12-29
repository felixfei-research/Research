import ASEPActualDegreeOneTrueRaisingResidualCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneHomogeneousTestTruncation (g:GlobalCloudL2) (hg:∀B,B.card≠2→g B=0):
    ∀S:Finset (Finset Site),∃T:Finset (Finset Site),
      (∀B∈T,B.card=2)∧(∀B∉T,(∑A∈S,lp.single 2 A (g A):GlobalCloudL2) B=0):=by
  intro S
  refine ⟨S.filter (fun B=>B.card=2),fun B hB=>(Finset.mem_filter.mp hB).2,?_⟩
  intro B hB
  have hh:(∑A∈S,lp.single 2 A (g A):GlobalCloudL2) B=∑A∈S,(lp.single 2 A (g A):GlobalCloudL2) B:=by
    change actualPalmL2CoeffEval B (∑A∈S,lp.single 2 A (g A))=_
    rw [map_sum];rfl
  rw [hh]
  apply Finset.sum_eq_zero
  intro A hA
  by_cases he:A=B
  · subst A
    rw [lp.single_apply,Pi.single_eq_same]
    exact hg B (fun h=>hB (Finset.mem_filter.mpr ⟨hA,h⟩))
  · rw [lp.single_apply,Pi.single_eq_of_ne (Ne.symm he)]

theorem actualPalmTaggedTrueRaisingResidualGlobal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam mu:ℝ) (hlam:0<lam) (hmu:0<mu) (k:Fin 2)
    (g:GlobalCloudL2) (hg:∀B,B.card≠2→g B=0)
    (hW:((∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z))≠⊤):
    let W:=(∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)
    let E:=complexExchangeEnergy 2 g
    ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
      actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k)‖≤
      (∑i:Fin 4,ENNReal.ofReal (p i))*
      ((15552*W*E)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)*E^(1/2:ℝ)+
        ((18:ℝ≥0∞)*W)^(1/2:ℝ)*((2304000:ℝ≥0∞)*E)^(1/2:ℝ)+(960*W*E)^(1/2:ℝ)):=by
  intro W E
  let R:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
      actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k
  let P:=∑i:Fin 4,ENNReal.ofReal (p i)
  let H:=fun e:ℝ≥0∞=>P*((15552*W*e)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)*e^(1/2:ℝ)+
        ((18:ℝ≥0∞)*W)^(1/2:ℝ)*((2304000:ℝ≥0∞)*e)^(1/2:ℝ)+(960*W*e)^(1/2:ℝ))
  let G:=fun S:Finset (Finset Site)=>(∑A∈S,lp.single 2 A (g A):GlobalCloudL2)
  have hG:Tendsto G atTop (𝓝 g):=lp.hasSum_single (by norm_num) g
  have hP:P≠⊤:=ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top)
  have hn (c:ℝ≥0∞) (hc:c≠⊤):c*W≠⊤:=ENNReal.mul_ne_top hc hW
  have hpow (c:ℝ≥0∞) (hc:c≠⊤):c^(1/2:ℝ)≠⊤:=by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hH:Continuous H:=by
    unfold H
    apply (ENNReal.continuous_const_mul hP).comp
    apply Continuous.add
    · apply Continuous.add
      · apply Continuous.add
        · exact ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (hn 15552 (by norm_num)))
        · exact (ENNReal.continuous_const_mul (ENNReal.mul_ne_top (hpow 8800 (by norm_num)) (hpow (2*W) (hn 2 (by norm_num))))).comp ENNReal.continuous_rpow_const
      · exact (ENNReal.continuous_const_mul (hpow (18*W) (hn 18 (by norm_num)))).comp
          (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (by norm_num)))
    · exact ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (hn 960 (by norm_num)))
  have hinner:Continuous (fun x:GlobalCloudL2=>inner ℂ x R):=continuous_id.inner continuous_const
  have hleft:Tendsto (fun S=>ENNReal.ofReal ‖inner ℂ (G S) R‖) atTop (𝓝 (ENNReal.ofReal ‖inner ℂ g R‖)):=
    ((ENNReal.continuous_ofReal.comp (continuous_norm.comp hinner)).tendsto g).comp hG
  have hright:Tendsto (fun S=>H (complexExchangeEnergy 2 (G S))) atTop (𝓝 (H E)):=
    ((hH.comp (actualPalmReferenceEnergyContinuous 2)).tendsto g).comp hG
  change ENNReal.ofReal ‖inner ℂ g R‖≤H E
  apply le_of_tendsto_of_tendsto' hleft hright
  intro S
  obtain ⟨T,hT,hSupp⟩:=actualDegreeOneHomogeneousTestTruncation g hg S
  exact actualPalmTaggedTrueRaisingResidualPairBound ρ hρ hρ1 p hp hpos lam mu hlam hmu k (G S) T hT hSupp (actualPalmReferenceEnergyFinite 2 (G S))

#print axioms actualDegreeOneHomogeneousTestTruncation
#print axioms actualPalmTaggedTrueRaisingResidualGlobal
end
end ASEPTwoPin
