import ASEPActualPalmPhysicalResidualLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualTaggedResidualWeightedUniformConstant (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):ℝ≥0∞:=
  ENNReal.ofReal ((∑i:Fin 4,‖actualPalmTaggedDriftCoeffWeight ρ p k i‖)^2)*4*
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (actualTransportEnergyDominant ρ (actualPalmTaggedVelocity p) z))

theorem actualTaggedResidualWeightedUniformConstantFinite (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    actualTaggedResidualWeightedUniformConstant ρ p k≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
    (actualDegreeOneTransportEnergyDominantFinite ρ hρ _ hv)

theorem actualTaggedCorrectorWeightedErrorUniform (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (lam:ℝ) (hlam:0≤lam):
    (∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)≤actualTaggedResidualWeightedUniformConstant ρ p k:=by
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
    have hdom:0≤actualTransportEnergyDominant ρ v z:=actualTransportEnergyDominant_nonneg ρ v z
    calc
      _≤4*actualTransportEnergyDominant ρ v z*C^2:=mul_le_mul_of_nonneg_left hC2 (by positivity)
      _=_:=by ring
  apply (lintegral_mono hbound).trans_eq
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))]
  rfl

theorem actualDegreeOneTransportMultiplierUpperMass (lam ρ:ℝ) (hlam:0<lam) (v:Fin 2→ℝ) (z:UnitTorus2):
    ‖actualDegreeOneTransportMultiplier lam ρ v z‖≤lam⁻¹:=by
  apply (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hlam.le)).mp
  rw [actualDegreeOneTransportMultiplierNorm,inv_pow]
  unfold actualDegreeOneTransportKernel
  rw [one_div]
  apply inv_anti₀ (sq_pos_of_pos hlam)
  nlinarith [scalarTorusSymbol_nonneg z,mul_nonneg hlam.le (scalarTorusSymbol_nonneg z),sq_nonneg (scalarTorusSymbol z),sq_nonneg (actualReferenceFiberDrift ρ v z)]

theorem actualPalmTaggedCorrectorSequenceUpperMass (lam ρ:ℝ) (hlam:0<lam) (p:Fin 4→ℝ) (k:Fin 2):
    ‖actualPalmTaggedCorrectorSequence lam ρ hlam p k‖≤lam⁻¹*‖actualPalmTaggedDriftSequence ρ p k‖:=by
  apply (actualDegreeOneWeightedOperatorNorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hlam.le)).mpr
  exact actualDegreeOneTransportMultiplierUpperMass lam ρ hlam _

theorem actualPalmTaggedCorrectorAllMassAtTop (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):
    Tendsto (fun lam:ℝ=>actualPalmTaggedCorrectorAllMass lam ρ p k) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h:=tendsto_inv_atTop_zero.mul_const (‖actualPalmTaggedDriftSequence ρ p k‖)
  rw [zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _=>norm_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  simpa [actualPalmTaggedCorrectorAllMass,hlam] using actualPalmTaggedCorrectorSequenceUpperMass lam ρ hlam p k

theorem actualPalmTaggedCorrectorResidualAtTop (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2):
    Tendsto (fun lam:ℝ=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k) atTop (𝓝 0):=by
  let G:=actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos
  have hz:G 0=0:=by simpa [G] using (actualDegreeOneTrueResidualSub ρ hρ hρ1 p hp hpos 0 0)
  have h: Tendsto (fun lam:ℝ=>G (actualPalmTaggedCorrectorAllMass lam ρ p k)) atTop (𝓝 0):=by
    rw [←hz]
    exact ((actualDegreeOneTrueResidualContinuous ρ hρ hρ1 p hp hpos).tendsto 0).comp (actualPalmTaggedCorrectorAllMassAtTop ρ p k)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  simp only [actualPalmTaggedCorrectorAllMass,dif_pos hlam,G]
  exact (actualPalmTaggedCorrectorResidualExact ρ hρ hρ1 p hp hpos lam hlam k).symm

#print axioms actualTaggedCorrectorWeightedErrorUniform
#print axioms actualPalmTaggedCorrectorSequenceUpperMass
#print axioms actualPalmTaggedCorrectorResidualAtTop
end
end ASEPTwoPin
