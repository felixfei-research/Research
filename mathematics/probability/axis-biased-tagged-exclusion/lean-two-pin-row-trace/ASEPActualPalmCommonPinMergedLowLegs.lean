import ASEPActualPalmCommonPinMergedContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualCommonLowParentWeight (n:ℕ):ℝ≥0∞:=
  9216000*((n+1:ℕ):ℝ≥0∞)^2

def actualCommonSeparatedWeight (n:ℕ) (δ ρ:ℝ) (v:Fin 2→ℝ):ℝ≥0∞:=
  ENNReal.ofReal ((driftSpeed ρ v)^2)*(32*(n:ℝ≥0∞))*
      (((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (80*δ*Real.log (2+((n+1:ℕ):ℝ)/δ))*(36000*((n+1:ℕ):ℝ≥0∞)))

theorem actualPalmMergedPinLowParent (n:ℕ) (hn:0<n) (r ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (u g:GlobalCloudL2) (hG:∀B,B.card≠n+1→g B=0)
    (hE:complexExchangeEnergy (n+1) g≠⊤):
    ENNReal.ofReal (‖actualPalmMergedPinPair ρ v a (actualFixedBallLp n hn r u) g‖^2)≤
      actualCommonLowParentWeight n*actualCommonLowRadiusMass n hn r ρ v u (actualReferenceVecL2 u)*
      complexExchangeEnergy (n+1) g:=by
  let U:=actualFixedBallLp n hn r u
  have hU:∀B,B.card≠n→U B=0:=actualFixedBallLpHomogeneous n hn r u
  unfold actualPalmMergedPinPair
  rw [actualPalmCommonPinMergedPair n ρ v a U g hU hG]
  unfold actualCommonPinDriftPair
  have h:=actualCommonPinRadiusPairing n ρ v a (freeTupleSpectrum (actualFreeTupleSeq n U (actualReferenceVecL2 U))) g (actualReferenceVecL2 g) hE
  apply h.trans
  have hM:=actualCommonLowParentDriftMass n hn r ρ v u (actualReferenceVecL2 u)
  change (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*
      (parentRadiusLog z)^2*‖freeTupleSpectrum (actualFreeTupleSeq n U (actualReferenceVecL2 U)) z‖^2))≤_ at hM
  apply (mul_le_mul_right' hM _).trans_eq
  unfold actualCommonLowParentWeight
  ring

theorem actualPalmMergedPinSeparated (n:ℕ) (hn:0<n) (δ ρ:ℝ) (hδ:0<δ) (hδ1:δ≤1/4)
    (v:Fin 2→ℝ) (a:Site) (u g:GlobalCloudL2) (hU:∀ B,B.card≠n→u B=0)
    (hE:complexExchangeEnergy (n+1) g≠⊤):
    let H:=actualCloudPack (actualPhysicalHighProjection n hn (√δ) u (actualReferenceVecL2 u))
      (actualPhysicalHighProjectionL2 n hn (√δ) u (actualReferenceVecL2 u))
    let G:=actualFixedBallLp (n+1) (by omega) δ g
    ENNReal.ofReal (‖actualPalmMergedPinPair ρ v a H G‖^2)≤
      actualCommonSeparatedWeight n δ ρ v*complexExchangeEnergy n u*complexExchangeEnergy (n+1) g:=by
  intro H G
  have hH:∀ B,B.card≠n→H B=0:=by
    intro B hB
    change actualPhysicalHighProjection n hn (√δ) u _ B=0
    unfold actualPhysicalHighProjection
    rw [hU B hB,actualPhysicalBallProjection_homogeneous _ _ _ _ _ B hB,sub_self]
  have hG:∀ B,B.card≠n+1→G B=0:=actualFixedBallLpHomogeneous (n+1) (by omega) δ g
  unfold actualPalmMergedPinPair
  rw [actualPalmCommonPinMergedPair n ρ v a H G hH hG]
  unfold actualCommonPinDriftPair
  have h:=actualSeparatedHighLowCommonPairing n hn δ hδ hδ1 ρ v a u g (actualReferenceVecL2 u) (actualReferenceVecL2 g) hE
  apply h.trans_eq
  unfold actualCommonSeparatedWeight
  ring

#print axioms actualPalmMergedPinLowParent
#print axioms actualPalmMergedPinSeparated
end
end ASEPTwoPin
