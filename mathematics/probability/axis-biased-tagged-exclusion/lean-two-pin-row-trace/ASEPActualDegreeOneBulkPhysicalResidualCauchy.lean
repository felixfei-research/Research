import ASEPActualDegreeOneClosedGeneratorRaising
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneBulkPhysicalDefectEnnreal (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤)
    (v:Site) (hv:neighbor 0 v):
    ENNReal.ofReal ‖actualDegreeOneBulkPhysicalTestPair ρ v u g S-
      (Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkPhysicalPairing 1 v (actualDegreeOneCloudCoeff u) g‖≤
        (1944*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)*complexExchangeEnergy 2 g)^(1/2:ℝ):=by
  have h:=ENNReal.ofReal_le_ofReal (actualDegreeOneBulkPhysicalDefectAllDirections ρ hρ hρ1 u g S hc hs hU hG v hv)
  rw [ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(1944:ℝ)),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal hU,ENNReal.ofReal_toReal hG] at h
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  have hpow (t:ℝ≥0∞): (t^2)^(1/2:ℝ)=t:=by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
  rwa [hpow] at hh

theorem actualPalmTaggedPhysicalBulkRaisingPairBound (lam mu ρ:ℝ) (hlam:0<lam) (hmu:0<mu)
    (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (k:Fin 2) (v:Site) (hv:v≠0) (hvN:neighbor 0 v)
    (g:Finset Site→ℂ) (S:Finset (Finset Site)) (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (hg:Summable fun B=>‖g B‖^2) (hG:complexExchangeEnergy 2 g≠⊤):
    let W:=(∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)
    ENNReal.ofReal ‖actualDegreeOneBulkPhysicalTestPair ρ v (actualPalmTaggedCorrectorSequence lam ρ hlam p k-
      actualPalmTaggedCorrectorSequence mu ρ hmu p k) g S‖≤
      (15552*W*complexExchangeEnergy 2 g)^(1/2:ℝ)+
        (8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)*(complexExchangeEnergy 2 g)^(1/2:ℝ):=by
  intro W
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k-actualPalmTaggedCorrectorSequence mu ρ hmu p k
  let f:=actualDegreeOneCloudCoeff u
  let A:=actualDegreeOneBulkPhysicalTestPair ρ v u g S
  let B:=actualBulkPhysicalPairing 1 v f g
  let s:ℂ:=Real.sqrt (ρ*(1-ρ))
  have hfE:complexExchangeEnergy 1 f≠⊤:=by
    apply ne_top_of_le_ne_top _ (actualReferenceEnergy_le_mass 1 f)
    apply ENNReal.mul_ne_top (by norm_num)
    unfold homogeneousSqMass
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualDegreeOneCloudCoeff_summable u)]
    apply ENNReal.tsum_le_tsum
    intro B;split_ifs <;> simp [f]
  have hD:=actualDegreeOneBulkPhysicalDefectEnnreal ρ hρ hρ1 u g S hc hs hfE hG v hvN
  have hD':ENNReal.ofReal ‖A-s*B‖≤(15552*W*complexExchangeEnergy 2 g)^(1/2:ℝ):=by
    apply hD.trans
    apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    have he:=actualPalmTaggedCorrectorReferencePairBound lam mu ρ hlam hmu p k
    change complexExchangeEnergy 1 f≤8*W at he
    apply (mul_le_mul_right' (mul_le_mul_left' he 1944) _).trans_eq
    ring
  have hB:=actualPalmTaggedBulkRaisingDualPairBound lam mu ρ hlam hmu p k v hv hvN g hg hG
  have hB':ENNReal.ofReal ‖s*B‖≤(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)*(complexExchangeEnergy 2 g)^(1/2:ℝ):=by
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    have hscale:ENNReal.ofReal ‖s‖≤1:=by
      have h:‖s‖≤1:=actualBernoulliScaleNormBound ρ hρ hρ1
      exact (ENNReal.ofReal_le_ofReal h).trans_eq (by norm_num)
    exact (mul_le_mul_right' hscale _).trans (by simpa [B,f,u,W] using hB)
  have h:=norm_add_le (A-s*B) (s*B)
  rw [sub_add_cancel] at h
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add hD' hB'

#print axioms actualDegreeOneBulkPhysicalDefectEnnreal
#print axioms actualPalmTaggedPhysicalBulkRaisingPairBound
end
end ASEPTwoPin
