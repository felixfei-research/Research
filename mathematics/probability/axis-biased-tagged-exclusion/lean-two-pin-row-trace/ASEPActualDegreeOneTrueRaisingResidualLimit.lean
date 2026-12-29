import ASEPActualDegreeOneTrueRaisingResidualGlobal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualTaggedCorrectorWeightedErrorFinite (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0) (lam:ℝ) (hlam:0≤lam):
    (∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)≠⊤:=by
  let v:=actualPalmTaggedVelocity p
  let F:=actualPalmTaggedFourierSource ρ p k
  let C:=∑i:Fin 4,‖actualPalmTaggedDriftCoeffWeight ρ p k i‖
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hbound:∀z:UnitTorus2,actualTaggedCorrectorWeightedError lam ρ p k z≤
      ENNReal.ofReal (C^2)*4*ENNReal.ofReal (actualTransportEnergyDominant ρ v z):=by
    intro z
    rw [mul_assoc,←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold actualDegreeOneTransportCorrector
    rw [←sub_mul,norm_mul,mul_pow]
    change scalarTorusSymbol z*actualTransportLogWeight z*(‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2*‖F z‖^2)≤_
    rw [←mul_assoc]
    apply (mul_le_mul_of_nonneg_right (actualDegreeOneTransportDifferenceDomination lam ρ hlam v z) (sq_nonneg _)).trans
    have hF:=actualPalmTaggedFourierSourceBound ρ p k z
    have hC2:‖F z‖^2≤C^2:=(sq_le_sq₀ (norm_nonneg _) hC).mpr hF
    have hdom:0≤actualTransportEnergyDominant ρ v z:=by
      unfold actualTransportEnergyDominant
      have h:=scalarTorusSymbol_nonneg z
      rw [←actualDegreeOneTransportMultiplierNorm]
      unfold actualTransportLogWeight
      positivity
    calc
      _≤4*actualTransportEnergyDominant ρ v z*C^2:=mul_le_mul_of_nonneg_left hC2 (by positivity)
      _=_:=by ring
  apply ne_top_of_le_ne_top _ (lintegral_mono hbound)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
    (actualDegreeOneTransportEnergyDominantFinite ρ hρ v hv)

theorem actualPalmTaggedTrueRaisingResidualUnitCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (ε:ℝ≥0∞) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀g:GlobalCloudL2,(∀B,B.card≠2→g B=0)→complexExchangeEnergy 2 g≤1→
      ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k)‖<ε:=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  let W:=fun lm:ℝ×ℝ=>(∫⁻ z,actualTaggedCorrectorWeightedError lm.1 ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError lm.2 ρ p k z)
  let P:=∑i:Fin 4,ENNReal.ofReal (p i)
  let H:=fun w:ℝ≥0∞=>P*((15552*w)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*w)^(1/2:ℝ)+
        ((18:ℝ≥0∞)*w)^(1/2:ℝ)*(2304000:ℝ≥0∞)^(1/2:ℝ)+(960*w)^(1/2:ℝ))
  have hlim:Tendsto (fun lam:ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z) L (𝓝 0):=
    (actualPalmTaggedDegreeOneTransportLimits ρ hρ p k hv).2
  have hf:Tendsto (fun lm:ℝ×ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lm.1 ρ p k z) (L×ˢL) (𝓝 0):=hlim.comp tendsto_fst
  have hs:Tendsto (fun lm:ℝ×ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lm.2 ρ p k z) (L×ˢL) (𝓝 0):=hlim.comp tendsto_snd
  have hW:Tendsto W (L×ˢL) (𝓝 0):=by simpa [W] using hf.add hs
  have hP:P≠⊤:=ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top)
  have hpow (c:ℝ≥0∞) (hc:c≠⊤):c^(1/2:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hH:Continuous H:=by
    unfold H
    apply (ENNReal.continuous_const_mul hP).comp
    apply Continuous.add
    · apply Continuous.add
      · apply Continuous.add
        · exact ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (by norm_num))
        · exact (ENNReal.continuous_const_mul (hpow 8800 (by norm_num))).comp
            (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (by norm_num)))
      · exact (ENNReal.continuous_mul_const (hpow 2304000 (by norm_num))).comp
          (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (by norm_num)))
    · exact ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (by norm_num))
  have hz:H 0=0:=by unfold H;norm_num [ENNReal.zero_rpow_of_pos]
  have hHW:Tendsto (H∘W) (L×ˢL) (𝓝 0):=by rw [←hz];exact (hH.tendsto 0).comp hW
  have he:∀ᶠlm in L×ˢL,H (W lm)<ε:=hHW (Iio_mem_nhds hε)
  have hposL:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  have hposF:∀ᶠlm:ℝ×ℝ in L×ˢL,0<lm.1:=tendsto_fst.eventually hposL
  have hposS:∀ᶠlm:ℝ×ℝ in L×ˢL,0<lm.2:=tendsto_snd.eventually hposL
  filter_upwards [he,hposF,hposS] with lm he h1 h2
  intro g hg hE
  have hWF:W lm≠⊤:=ENNReal.add_ne_top.mpr ⟨actualTaggedCorrectorWeightedErrorFinite ρ hρ p k hv lm.1 h1.le,
    actualTaggedCorrectorWeightedErrorFinite ρ hρ p k hv lm.2 h2.le⟩
  apply (actualPalmTaggedTrueRaisingResidualGlobal ρ hρ hρ1 p hp hpos lm.1 lm.2 h1 h2 k g hg hWF).trans_lt
  apply lt_of_le_of_lt _ he
  unfold H
  change P*((15552*W lm*complexExchangeEnergy 2 g)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W lm)^(1/2:ℝ)*(complexExchangeEnergy 2 g)^(1/2:ℝ)+
    ((18:ℝ≥0∞)*W lm)^(1/2:ℝ)*((2304000:ℝ≥0∞)*complexExchangeEnergy 2 g)^(1/2:ℝ)+(960*W lm*complexExchangeEnergy 2 g)^(1/2:ℝ))≤_
  have hR:∀a:ℝ≥0∞,(a*complexExchangeEnergy 2 g)^(1/2:ℝ)≤a^(1/2:ℝ):=by
    intro a;apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    exact (mul_le_mul_left' hE a).trans_eq (mul_one _)
  have hE':(complexExchangeEnergy 2 g)^(1/2:ℝ)≤1:=by
    simpa using ENNReal.rpow_le_rpow hE (by norm_num:0≤(1/2:ℝ))
  apply mul_le_mul_left'
  apply add_le_add
  · apply add_le_add
    · apply add_le_add (hR _) ((mul_le_mul_left' hE' _).trans_eq (mul_one _))
    · exact mul_le_mul_left' (hR _) _
  · exact hR _

#print axioms actualTaggedCorrectorWeightedErrorFinite
#print axioms actualPalmTaggedTrueRaisingResidualUnitCauchy
end
end ASEPTwoPin
