import ASEPActualDegreeOneBulkFiberTrace
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneCharacterNegNorm (q:Fin 2→ℤ) (z:UnitTorus2):
    ‖mFourier (-q) z-1‖=‖mFourier q z-1‖:=by
  rw [mFourier_neg,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj];simp

theorem actualDegreeOneNeighborSymbolBound (v:Site) (hvN:neighbor (0,0) v) (z:UnitTorus2):
    ‖1-mFourier (-(actualPalmSiteIndex v)) z‖^2≤scalarTorusSymbol z:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (neighbor_mem (0,0) v hvN)
  rw [norm_sub_rev,actualDegreeOneCharacterNegNorm]
  unfold scalarTorusSymbol
  have hh (i:Fin 4):actualPalmSiteIndex (neighborAt (0,0) i)=if i=0 then jointIndex 1 0 else if i=1 then -(jointIndex 1 0) else if i=2 then jointIndex 0 1 else -(jointIndex 0 1):=by
    funext j;fin_cases i <;> fin_cases j <;> simp [actualPalmSiteIndex,actualPalmSiteAxis,neighborAt,jointIndex]
  rw [hh]
  fin_cases i
  · change ‖mFourier (jointIndex 1 0) z-1‖^2≤_;exact le_add_of_nonneg_right (sq_nonneg _)
  · change ‖mFourier (-(jointIndex 1 0)) z-1‖^2≤_;rw [actualDegreeOneCharacterNegNorm];exact le_add_of_nonneg_right (sq_nonneg _)
  · change ‖mFourier (jointIndex 0 1) z-1‖^2≤_;exact le_add_of_nonneg_left (sq_nonneg _)
  · change ‖mFourier (-(jointIndex 0 1)) z-1‖^2≤_;rw [actualDegreeOneCharacterNegNorm];exact le_add_of_nonneg_left (sq_nonneg _)

theorem actualDegreeOneChildTraceLog (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hE:complexExchangeEnergy 2 g≠⊤) (v:Site) (hv:v≠(0,0)):
    ∀ᵐ z:UnitTorus2 ∂volume,
      ENNReal.ofReal (‖actualReferenceFiberOfSpectrum 2 (by omega) g hg z {(0,0),v}‖^2)≤
      ENNReal.ofReal (8800*Real.log (2+2/physicalMomentumRadius z))*actualFiberEnergy 2 (actualReferenceFiberOfSpectrum 2 (by omega) g hg z):=by
  filter_upwards [actualReferenceFiber_ae_finite 2 (by omega) g hg hE,actualReferencePrincipal_nonzero] with z hfin hK
  let K:ℝ×ℝ:=(-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))
  let u:=fun A:JointDegreeRep 2=>jointMomentumSpectrum (physicalJointSeq 2 g hg A) z
  let f:=actualReferenceFiberOfSpectrum 2 (by omega) g hg z
  have hf:f=actualCovariantFiber 2 (by omega) (fun p=>mFourier p (realToUnitTorus K)) u:=by
    unfold f actualReferenceFiberOfSpectrum
    simp_rw [negativeJointPhysicalCharacter]
    rfl
  have hK0:|K.1|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hK1:|K.2|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hKn:0<K.1^2+K.2^2:=by dsimp [K];simpa using hK
  have h:=actualPhysicalPairLog 2 (by omega) K u hK0 hK1 hKn (by rw [←hf];exact hfin.2) (by rw [←hf];exact hfin.1) v hv
  rw [←hf] at h
  let B:ActualBulkChildPair 1 v:=⟨{(0,0),v},by
    constructor
    · rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hv)];simp
    · simp⟩
  have hB:ENNReal.ofReal (‖f {(0,0),v}‖^2)≤actualFiberPairSq 2 f v:=by
    rw [←actualBulkChildPairMass 1 v hv f]
    exact ENNReal.le_tsum B
  apply hB.trans
  convert h using 1
  unfold physicalMomentumRadius K
  simp
  <;> ring_nf <;> rfl

#print axioms actualDegreeOneNeighborSymbolBound
#print axioms actualDegreeOneChildTraceLog
end
end ASEPTwoPin
