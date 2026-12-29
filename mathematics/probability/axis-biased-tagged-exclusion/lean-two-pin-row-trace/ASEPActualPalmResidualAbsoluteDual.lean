import ASEPActualPalmResidualUniformWeightedError
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPalmResidualUniformDualConstant (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):ℝ≥0∞:=
  let W:=2*actualTaggedResidualWeightedUniformConstant ρ p k
  actualDegreeOneTrueResidualConstant ρ p*(8*W)^(1/2:ℝ)+
  (∑i:Fin 4,ENNReal.ofReal (p i))*((15552*W)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)+
      (18*W)^(1/2:ℝ)*(2304000:ℝ≥0∞)^(1/2:ℝ)+(960*W)^(1/2:ℝ))

theorem actualPalmResidualUniformDualConstantFinite (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    actualPalmResidualUniformDualConstant ρ p k≠⊤:=by
  unfold actualPalmResidualUniformDualConstant
  dsimp only
  have hW:actualTaggedResidualWeightedUniformConstant ρ p k≠⊤:=actualTaggedResidualWeightedUniformConstantFinite ρ hρ p k hv
  have hC:=actualDegreeOneTrueResidualConstantFinite ρ p
  have hP:(∑i:Fin 4,ENNReal.ofReal (p i))≠⊤:=ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top)
  have hp (c:ℝ≥0∞) (hc:c≠⊤):c^(1/2:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hw (c:ℝ≥0∞) (hc:c≠⊤):(c*(2*actualTaggedResidualWeightedUniformConstant ρ p k))^(1/2:ℝ)≠⊤:=
    hp _ (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top (by norm_num) hW))
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC (hw 8 (by norm_num)),ENNReal.mul_ne_top hP
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hw 15552 (by norm_num),
      ENNReal.mul_ne_top (hp 8800 (by norm_num)) (hw 2 (by norm_num))⟩,
      ENNReal.mul_ne_top (hw 18 (by norm_num)) (hp 2304000 (by norm_num))⟩,hw 960 (by norm_num)⟩)⟩

theorem actualPalmResidualReferenceUnitUniformDifference (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (lam mu:ℝ) (hlam:0<lam) (hmu:0<mu) (g:GlobalCloudL2)
    (hE1:complexExchangeEnergy 1 g≤1) (hE2:complexExchangeEnergy 2 g≤1):
    ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
      actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k)‖≤actualPalmResidualUniformDualConstant ρ p k:=by
  let W:=2*actualTaggedResidualWeightedUniformConstant ρ p k
  let V:=(∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)
  let r:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
      actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k
  have hV:V≤W:=by
    unfold V W
    rw [two_mul]
    exact add_le_add (actualTaggedCorrectorWeightedErrorUniform ρ p k lam hlam.le)
      (actualTaggedCorrectorWeightedErrorUniform ρ p k mu hmu.le)
  have hVf:V≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (actualTaggedResidualWeightedUniformConstantFinite ρ hρ p k hv)) hV
  have hr:actualDegreeAtMost 2 r:=by
    intro B hB
    change actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k B-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k B=0
    rw [actualPalmTaggedResidualDegree ρ hρ hρ1 p hp hpos lam k B hB,
      actualPalmTaggedResidualDegree ρ hρ hρ1 p hp hpos mu k B hB,sub_self]
  have hz:r ∅=0:=by
    change actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k ∅-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k ∅=0
    rw [actualPalmResidualEmptyZero,actualPalmResidualEmptyZero,sub_self]
  let u:=actualDegreeOneExtractSeq g
  let g1:=actualDegreeOneCloudLp u
  let g2:=actualCloudDegreeLpRestriction g 2
  have hu:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≤1:=by
    change complexExchangeEnergy 1 g1≤1
    unfold g1 u
    rw [actualDegreeOneExtractExact,actualCloudDegreeLpRestrictionEnergy];exact hE1
  have hg2:complexExchangeEnergy 2 g2≤1:=by unfold g2; rwa [actualCloudDegreeLpRestrictionEnergy]
  have h1:ENNReal.ofReal ‖inner ℂ g1 r‖≤actualDegreeOneTrueResidualConstant ρ p*(8*W)^(1/2:ℝ):=by
    unfold r
    rw [actualPalmTaggedCorrectorResidualExact ρ hρ hρ1 p hp hpos lam hlam k,
      actualPalmTaggedCorrectorResidualExact ρ hρ hρ1 p hp hpos mu hmu k,←actualDegreeOneTrueResidualSub]
    apply (actualDegreeOneTrueSingletonResidualGlobalDual ρ hρ hρ1 p hp hpos _ u).trans
    have hE:= (actualPalmTaggedCorrectorReferencePairBound lam mu ρ hlam hmu p k).trans (mul_le_mul_left' hV 8)
    have hE':(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u))^(1/2:ℝ)≤1:=by
      simpa using ENNReal.rpow_le_rpow hu (by norm_num:0≤(1/2:ℝ))
    exact ((mul_le_mul' (mul_le_mul_left' (ENNReal.rpow_le_rpow hE (by norm_num)) _) hE').trans_eq (mul_one _))
  have h2:=actualPalmTaggedTrueRaisingResidualGlobal ρ hρ hρ1 p hp hpos lam mu hlam hmu k g2
    (fun B hB=>by change actualCloudDegreeRestriction g 2 B=0;simp [actualCloudDegreeRestriction,hB]) hVf
  have hpow (a:ℝ≥0∞):(a*V*complexExchangeEnergy 2 g2)^(1/2:ℝ)≤(a*W)^(1/2:ℝ):=by
    apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    exact (mul_le_mul' (mul_le_mul_left' hV a) hg2).trans_eq (mul_one _)
  have hpowE (a:ℝ≥0∞):(a*complexExchangeEnergy 2 g2)^(1/2:ℝ)≤a^(1/2:ℝ):=by
    simpa using ENNReal.rpow_le_rpow (mul_le_mul_left' hg2 a) (by norm_num:0≤(1/2:ℝ))
  have hWpow (a:ℝ≥0∞):(a*V)^(1/2:ℝ)≤(a*W)^(1/2:ℝ):=ENNReal.rpow_le_rpow (mul_le_mul_left' hV a) (by norm_num)
  have h2':ENNReal.ofReal ‖inner ℂ g2 r‖≤
      (∑i:Fin 4,ENNReal.ofReal (p i))*((15552*W)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)+
      (18*W)^(1/2:ℝ)*(2304000:ℝ≥0∞)^(1/2:ℝ)+(960*W)^(1/2:ℝ)):=by
    apply h2.trans
    apply mul_le_mul_left'
    apply add_le_add
    · apply add_le_add
      · apply add_le_add (hpow 15552)
        exact (mul_le_mul' (mul_le_mul_left' (hWpow 2) _) (by simpa using hpowE 1)).trans_eq (mul_one _)
      · exact mul_le_mul' (hWpow 18) (hpowE 2304000)
    · exact hpow 960
  have hsplit:inner ℂ g r=inner ℂ g1 r+inner ℂ g2 r:=by
    unfold g1 u g2
    rw [actualDegreeOneExtractExact]
    exact actualDegreeTwoCenteredPairSplit g r hr hz
  change ENNReal.ofReal ‖inner ℂ g r‖≤_
  rw [hsplit]
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add h1 h2'

theorem actualPalmResidualReferenceUnitAbsolute (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (lam:ℝ) (hlam:0<lam) (g:GlobalCloudL2) (hE1:complexExchangeEnergy 1 g≤1) (hE2:complexExchangeEnergy 2 g≤1):
    ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k)‖≤actualPalmResidualUniformDualConstant ρ p k:=by
  let f:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k
  have hcont:Continuous (fun b:GlobalCloudL2=>ENNReal.ofReal ‖inner ℂ g (f-b)‖):=
    ENNReal.continuous_ofReal.comp ((continuous_const.inner (continuous_const.sub continuous_id)).norm)
  have hlim: Tendsto (fun mu:ℝ=>ENNReal.ofReal ‖inner ℂ g (f-actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k)‖)
      atTop (𝓝 (ENNReal.ofReal ‖inner ℂ g f‖)):=by
    simpa only [sub_zero] using (hcont.tendsto 0).comp (actualPalmTaggedCorrectorResidualAtTop ρ hρ hρ1 p hp hpos k)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with mu hmu
  exact actualPalmResidualReferenceUnitUniformDifference ρ hρ hρ1 p hp hpos k hv lam mu hlam hmu g hE1 hE2

#print axioms actualPalmResidualUniformDualConstantFinite
#print axioms actualPalmResidualReferenceUnitUniformDifference
#print axioms actualPalmResidualReferenceUnitAbsolute
end
end ASEPTwoPin
