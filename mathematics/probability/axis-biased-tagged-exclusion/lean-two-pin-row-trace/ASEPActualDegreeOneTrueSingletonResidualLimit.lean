import ASEPActualDegreeOneTrueSingletonResidualGlobal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmTaggedCorrectorResidualExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (k:Fin 2):
    actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k=
      actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos (actualPalmTaggedCorrectorSequence lam ρ hlam p k):=by
  have h1:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t
      (actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence lam ρ hlam p k)))
      (actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k) (Ici 0) 0:=by
    simpa only [actualPalmTaggedCorrectorCloudAllMass,actualPalmTaggedCorrectorAllMass,dif_pos hlam] using
      (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lam k).1
  have hG:actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k=
      actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos (actualPalmTaggedCorrectorSequence lam ρ hlam p k):=
    (h1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      ((actualDegreeOneTrueGeneratorSpec ρ hρ hρ1 p hp hpos _).1.derivWithin (uniqueDiffWithinAt_Ici 0))
  unfold actualPalmTaggedCorrectorResidual actualDegreeOneTrueResidual actualPalmTaggedReferenceGenerator actualPalmTaggedCorrectorAllMass
  rw [hG,dif_pos hlam]

theorem actualPalmTaggedTrueSingletonResidualUnitCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (ε:ℝ≥0∞) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀w:JointOrbitSeq,complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≤1→
      ENNReal.ofReal ‖inner ℂ (actualDegreeOneCloudLp w) (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k)‖<ε:=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  let W:=fun lm:ℝ×ℝ=>(∫⁻ z,actualTaggedCorrectorWeightedError lm.1 ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError lm.2 ρ p k z)
  let C:=actualDegreeOneTrueResidualConstant ρ p
  let H:=fun w:ℝ≥0∞=>C*(8*w)^(1/2:ℝ)
  have hlim:Tendsto (fun lam:ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z) L (𝓝 0):=
    (actualPalmTaggedDegreeOneTransportLimits ρ hρ p k hv).2
  have hf:Tendsto (fun lm:ℝ×ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lm.1 ρ p k z) (L×ˢL) (𝓝 0):=hlim.comp tendsto_fst
  have hs:Tendsto (fun lm:ℝ×ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lm.2 ρ p k z) (L×ˢL) (𝓝 0):=hlim.comp tendsto_snd
  have hW:Tendsto W (L×ˢL) (𝓝 0):=by simpa [W] using hf.add hs
  have hH:Continuous H:=(ENNReal.continuous_const_mul (actualDegreeOneTrueResidualConstantFinite ρ p)).comp
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul (by norm_num)))
  have hz:H 0=0:=by unfold H;norm_num [ENNReal.zero_rpow_of_pos]
  have hHW:Tendsto (H∘W) (L×ˢL) (𝓝 0):=by rw [←hz];exact (hH.tendsto 0).comp hW
  have he:∀ᶠlm in L×ˢL,H (W lm)<ε:=hHW (Iio_mem_nhds hε)
  have hposL:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  have hposF:∀ᶠlm:ℝ×ℝ in L×ˢL,0<lm.1:=tendsto_fst.eventually hposL
  have hposS:∀ᶠlm:ℝ×ℝ in L×ˢL,0<lm.2:=tendsto_snd.eventually hposL
  filter_upwards [he,hposF,hposS] with lm he h1 h2
  intro w hw
  rw [actualPalmTaggedCorrectorResidualExact ρ hρ hρ1 p hp hpos lm.1 h1 k,
    actualPalmTaggedCorrectorResidualExact ρ hρ hρ1 p hp hpos lm.2 h2 k,←actualDegreeOneTrueResidualSub]
  apply (actualDegreeOneTrueSingletonResidualGlobalDual ρ hρ hρ1 p hp hpos _ w).trans_lt
  apply lt_of_le_of_lt _ he
  unfold H
  have hE:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff (actualPalmTaggedCorrectorSequence lm.1 ρ h1 p k-
      actualPalmTaggedCorrectorSequence lm.2 ρ h2 p k))≤8*W lm:=actualPalmTaggedCorrectorReferencePairBound _ _ _ h1 h2 _ _
  have hpow: (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w))^(1/2:ℝ)≤1:=by
    simpa using ENNReal.rpow_le_rpow hw (by norm_num:0≤(1/2:ℝ))
  calc
    _≤C*(8*W lm)^(1/2:ℝ)*1:=mul_le_mul' (mul_le_mul_left' (ENNReal.rpow_le_rpow hE (by norm_num)) C) hpow
    _=_:=mul_one _

#print axioms actualPalmTaggedCorrectorResidualExact
#print axioms actualPalmTaggedTrueSingletonResidualUnitCauchy
end
end ASEPTwoPin
