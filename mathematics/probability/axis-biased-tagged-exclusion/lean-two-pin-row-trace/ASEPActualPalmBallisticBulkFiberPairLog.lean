import ASEPActualPalmBallisticTestFiberEnergyBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBulkReferenceFiberPairLog (n:ℕ) (hn:0<n) (f g:GlobalCloudL2) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v):
    ∀ᵐ z:UnitTorus2 ∂volume,
      let F:=actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z
      let G:=actualReferenceFiberOfSpectrum (n+1) (by omega) g (actualReferenceVecL2 g) z
      ENNReal.ofReal (‖actualBulkFiberPair n v F G‖^2)≤
        ENNReal.ofReal (4400*((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))*
        actualFiberEnergy (n+1) G*actualFiberEnergy n F:=by
  filter_upwards [actualReferenceSpectrum_finite n hn f,actualReferenceSpectrum_finite (n+1) (by omega) g,actualReferencePrincipal_nonzero] with z hF hG hK
  intro F G
  let K:ℝ×ℝ:=(-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))
  let u:=fun A:JointDegreeRep (n+1)=>jointMomentumSpectrum (physicalJointSeq (n+1) g (actualReferenceVecL2 g) A) z
  have hGid:G=actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u:=by
    unfold G actualReferenceFiberOfSpectrum
    simp_rw [negativeJointPhysicalCharacter]
    rfl
  have hK0:|K.1|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hK1:|K.2|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hKn:0<K.1^2+K.2^2:=by dsimp [K];simpa using hK
  have hr:physicalMomentumRadius z=√(K.1^2+K.2^2):=by unfold physicalMomentumRadius K;simp
  rw [hr,hGid]
  exact actualBulkPhysicalFiberLog n K u hK0 hK1 hKn F hF.2 v hv hvN (by rw [←hGid];exact hG.1) (by rw [←hGid];exact hG.2)

theorem actualBallisticBulkPolynomialAbsorption (n:ℕ) (q:ℝ) (hq:2≤q):
    let x:ℝ:=(n:ℝ)+1
    let y:ℝ:=(n:ℝ)+2
    x*y^2*(x^(-q))^2≤4∧x*y^2*(y^(-q))^2≤4:=by
  intro x y
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hy:1≤y:=by unfold y;linarith [show 0≤(n:ℝ) by positivity]
  have hxy:x≤y:=by unfold x y;linarith
  have hxy2:y≤2*x:=by unfold x y;linarith [show 0≤(n:ℝ) by positivity]
  have hX:=ballisticPolynomialWeightAbsorption x q 3 hx (by norm_num;linarith)
  have hY:=ballisticPolynomialWeightAbsorption y q 3 hy (by norm_num;linarith)
  constructor
  · calc
      _≤x*(2*x)^2*(x^(-q))^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hxy2 2) (by linarith)) (sq_nonneg _)
      _=4*(x^3*(x^(-q))^2):=by ring
      _≤4:=by linarith
  · calc
      _≤y*y^2*(y^(-q))^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (sq_nonneg _)) (sq_nonneg _)
      _=y^3*(y^(-q))^2:=by ring
      _≤4:=hY.trans (by norm_num)

#print axioms actualBulkReferenceFiberPairLog
#print axioms actualBallisticBulkPolynomialAbsorption
end
end ASEPTwoPin
