import ASEPActualDegreeOneCloudTrueEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPalmTaggedCorrectorGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):GlobalCloudL2:=
  (actualPalmTaggedCorrectorCloudGeneratorDomain ρ hρ hρ1 p hp hpos lam k).choose

theorem actualPalmTaggedCorrectorGeneratorSpec (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):
    HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualPalmTaggedCorrectorCloudAllMass lam ρ p k))
      (actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k) (Ici 0) 0 ∧
      actualDegreeAtMost 2 (actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k):=
  (actualPalmTaggedCorrectorCloudGeneratorDomain ρ hρ hρ1 p hp hpos lam k).choose_spec

theorem actualPalmTaggedCorrectorTrueEnergyCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lm:ℝ×ℝ=>ENNReal.ofReal (- (inner ℂ
      (actualPalmTaggedCorrectorCloudAllMass lm.1 ρ p k-actualPalmTaggedCorrectorCloudAllMass lm.2 ρ p k)
      (actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lm.1 k-actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lm.2 k)).re))
      (Filter.comap Prod.fst (nhdsWithin (0:ℝ) (Ioi 0)) ⊓ Filter.comap Prod.snd (nhdsWithin (0:ℝ) (Ioi 0))) (𝓝 0):=by
  let N:=nhdsWithin (0:ℝ) (Ioi 0)
  let P:Filter (ℝ×ℝ):=Filter.comap Prod.fst N ⊓ Filter.comap Prod.snd N
  have hf:Tendsto Prod.fst P N:=tendsto_iff_comap.mpr inf_le_left
  have hg:Tendsto Prod.snd P N:=tendsto_iff_comap.mpr inf_le_right
  have hlim:Tendsto (fun lam:ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z) N (𝓝 0):=
    (actualPalmTaggedDegreeOneTransportLimits ρ hρ p k hv).2
  have h1:=hlim.comp hf
  have h2:=hlim.comp hg
  have hfin:(16*actualPalmReferenceUpperConstant p)≠⊤:=ENNReal.mul_ne_top (by norm_num) (actualPalmReferenceUpperConstantFinite _)
  have hs:Tendsto (fun lm:ℝ×ℝ=>(16*actualPalmReferenceUpperConstant p)*((∫⁻ z,actualTaggedCorrectorWeightedError lm.1 ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError lm.2 ρ p k z))) P (𝓝 0):=by
    have hh:=((ENNReal.continuous_const_mul hfin).tendsto (0:ℝ≥0∞)).comp (by simpa using h1.add h2)
    simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs (Eventually.of_forall fun _=>zero_le _)
  have hp1:∀ᶠ lm:ℝ×ℝ in P,0<lm.1:=hf.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈N)
  have hp2:∀ᶠ lm:ℝ×ℝ in P,0<lm.2:=hg.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈N)
  filter_upwards [hp1,hp2] with lm hLam hMu
  exact actualPalmTaggedCorrectorTrueEnergyPairBound ρ hρ hρ1 p hp hpos lm.1 lm.2 hLam hMu k _ _
    (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lm.1 k).1
    (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lm.2 k).1

#print axioms actualPalmTaggedCorrectorGeneratorSpec
#print axioms actualPalmTaggedCorrectorTrueEnergyCauchy
end
end ASEPTwoPin
