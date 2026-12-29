import ASEPActualDegreeOneBulkPhysicalResidualCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmTaggedTrueRaisingResidualPairBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam mu:ℝ) (hlam:0<lam) (hmu:0<mu) (k:Fin 2)
    (g:GlobalCloudL2) (S:Finset (Finset Site)) (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0) (hG:complexExchangeEnergy 2 g≠⊤):
    let W:=(∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError mu ρ p k z)
    let E:=complexExchangeEnergy 2 g
    ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
      actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k)‖≤
      (∑i:Fin 4,ENNReal.ofReal (p i))*
      ((15552*W*E)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)*E^(1/2:ℝ)+
        ((18:ℝ≥0∞)*W)^(1/2:ℝ)*((2304000:ℝ≥0∞)*E)^(1/2:ℝ)+(960*W*E)^(1/2:ℝ)):=by
  intro W E
  let u:=actualPalmTaggedCorrectorSequence lam ρ hlam p k-actualPalmTaggedCorrectorSequence mu ρ hmu p k
  let vl:=actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k
  let vm:=actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos mu k
  have hcard:∀B,B.card≠2→g B=0:=by intro B hB;exact hs B (fun h=>hB (hc B h))
  have hzero (t:ℝ):inner ℂ g (actualPalmTaggedReferenceGenerator t ρ p k)=0:=by
    rw [lp.inner_eq_tsum]
    rw [←tsum_zero (L:=SummationFilter.unconditional (Finset Site)) (α:=ℂ)]
    apply tsum_congr
    intro B
    by_cases hB:B.card=2
    · rw [show actualPalmTaggedReferenceGenerator t ρ p k B=0 from actualDegreeOneCloudLp_degree _ B (by omega)];simp
    · rw [hcard B hB];simp
  unfold actualPalmTaggedCorrectorResidual
  rw [inner_sub_right,inner_sub_right,inner_sub_right,hzero lam,hzero mu,sub_zero,sub_zero,←inner_sub_right]
  change ENNReal.ofReal ‖inner ℂ g (vl-vm)‖≤_
  have hl:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence lam ρ hlam p k))) vl (Ici 0) 0:=by
    have h:actualPalmTaggedCorrectorCloudAllMass lam ρ p k=actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence lam ρ hlam p k):=by
      unfold actualPalmTaggedCorrectorCloudAllMass actualPalmTaggedCorrectorAllMass;rw [dif_pos hlam]
    rw [←h]
    exact (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lam k).1
  have hm:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence mu ρ hmu p k))) vm (Ici 0) 0:=by
    have h:actualPalmTaggedCorrectorCloudAllMass mu ρ p k=actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence mu ρ hmu p k):=by
      unfold actualPalmTaggedCorrectorCloudAllMass actualPalmTaggedCorrectorAllMass;rw [dif_pos hmu]
    rw [←h]
    exact (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos mu k).1
  have hd:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp u)) (vl-vm) (Ici 0) 0:=by
    simpa only [u,actualDegreeOneCloudLp_sub,map_sub] using hl.sub hm
  rw [actualDegreeOneClosedGeneratorRaisingPair ρ hρ hρ1 p hp hpos u (vl-vm) hd g S hc hs]
  apply (ENNReal.ofReal_le_ofReal (norm_sum_le Finset.univ _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  let j:=actualNearestTagKind i
  let d:=actualPalmDirection j
  let A:=actualDegreeOneBulkPhysicalTestPair ρ d u g S
  let B:=actualDegreeOneTagRaisingPair ρ j u g
  have hdN:neighbor 0 d:=by
    fin_cases i
    · change neighbor (0,0) (1,0);norm_num [neighbor]
    · change neighbor (0,0) (-1,0);norm_num [neighbor]
    · change neighbor (0,0) (0,1);norm_num [neighbor]
    · change neighbor (0,0) (0,-1);norm_num [neighbor]
  have hd0:d≠0:=by fin_cases i <;> decide
  have hg:Summable fun B=>‖g B‖^2:=by
    apply summable_of_ne_finset_zero (s:=S)
    intro B hB
    simp [hs B hB]
  have hA:=actualPalmTaggedPhysicalBulkRaisingPairBound lam mu ρ hlam hmu hρ.le hρ1.le p k d hd0 hdN g S hc hs hg hG
  have hB:=actualPalmTaggedRaisingResidualPairBound lam mu ρ hlam hmu p k j g hg hcard hG
  have hscale:ENNReal.ofReal (Real.sqrt (ρ*(1-ρ)))≤1:=by
    rw [←abs_of_nonneg (Real.sqrt_nonneg _),←Real.norm_eq_abs,←Complex.norm_real]
    exact (ENNReal.ofReal_le_ofReal (actualBernoulliScaleNormBound ρ hρ.le hρ1.le)).trans_eq (by norm_num)
  change ENNReal.ofReal ‖(p i:ℂ)*(A+B)‖≤_
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  apply mul_le_mul_left'
  apply (ENNReal.ofReal_le_ofReal (norm_add_le A B)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  have hB':ENNReal.ofReal ‖B‖≤((18:ℝ≥0∞)*W)^(1/2:ℝ)*((2304000:ℝ≥0∞)*E)^(1/2:ℝ)+(960*W*E)^(1/2:ℝ):=by
    apply hB.trans
    exact (mul_le_mul_right' hscale _).trans_eq (one_mul _)
  change ENNReal.ofReal ‖A‖≤(15552*W*E)^(1/2:ℝ)+(8800:ℝ≥0∞)^(1/2:ℝ)*(2*W)^(1/2:ℝ)*E^(1/2:ℝ) at hA
  exact (add_le_add hA hB').trans_eq (by ac_rfl)

#print axioms actualPalmTaggedTrueRaisingResidualPairBound
end
end ASEPTwoPin
