import ASEPActualPalmBallisticPreservingPolynomialGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualMeanConveyorRemainderForm (u v:GlobalCloudL2):ℂ:=
  actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward) u v-actualOrdinaryTranslationSkewPair tyEquiv u v

theorem actualMeanConveyorPolynomialPair (k:ℕ) (u v:GlobalCloudL2)
    (hu:∀B,B.card≠k+1→u B=0) (hv:∀B,B.card≠k+1→v B=0):
    ENNReal.ofReal (‖actualMeanConveyorRemainderForm u v‖^2)≤
      (24+9*(4608:ℝ≥0∞)^2)*((k+2:ℕ):ℝ≥0∞)^2*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+1) v:=by
  let U:=actualCloudPermutationLp tyEquiv.symm u
  let V:=actualCloudPermutationLp tyEquiv.symm v
  have hUc:∀B,B.card≠k+1→U B=0:=actualCloudPermutationHomogeneous _ _ u hu
  have hVc:∀B,B.card≠k+1→V B=0:=actualCloudPermutationHomogeneous _ _ v hv
  have hE (g:GlobalCloudL2):complexExchangeEnergy (k+1) (actualCloudPermutationLp tyEquiv.symm g)=complexExchangeEnergy (k+1) g:=by
    change complexExchangeEnergy (k+1) (actualCloudPermutation tyEquiv.symm g)=_
    have h:actualCloudPermutation tyEquiv.symm g=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) (1:ℤ))) g:=funext (fun B=>(actualVerticalOrdinaryShiftExact g B).2)
    rw [h,actualCloudTranslateEnergy]
  have he:=actualUnrestrictedRPBothL2 (k+1) (by omega) U V (actualReferenceVecL2 U) (actualReferenceVecL2 V) hUc hVc
  unfold actualMeanConveyorRemainderForm
  rw [actualPalmVerticalMeanConveyorRP]
  change ENNReal.ofReal (‖actualOrdinaryTranslationSkewPair tyEquiv u v-actualRPFormL2 U V-actualOrdinaryTranslationSkewPair tyEquiv u v‖^2)≤_
  rw [show actualOrdinaryTranslationSkewPair tyEquiv u v-actualRPFormL2 U V-actualOrdinaryTranslationSkewPair tyEquiv u v= -actualRPFormL2 U V by ring,norm_neg]
  unfold U V at he
  rw [hE,hE] at he
  apply he.trans
  have hK:((k+1:ℕ):ℝ≥0∞)≤((k+2:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.le_succ (k+1)
  calc
    _=(24+9*(4608:ℝ≥0∞)^2)*((k+1:ℕ):ℝ≥0∞)^2*complexExchangeEnergy (k+1) u*complexExchangeEnergy (k+1) v:=by ring
    _≤_:=mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' (pow_le_pow_left' hK 2) _) _) _

theorem actualPalmBallisticPinnedMeanGlobalBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:4≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let K:=ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    ENNReal.ofReal ((∑k∈D,‖actualPhysicalPinnedAnchorForm ρ j (u (k+1)) (H k)‖)^2)≤
      (ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(32*(4792320000:ℝ≥0∞)^2+8*1544))*K*E*(∑'k:ℕ,Z k) ∧
    ENNReal.ofReal ((∑k∈D,‖actualMeanConveyorRemainderForm (u (k+1)) (H k)‖)^2)≤
      (24+9*(4608:ℝ≥0∞)^2)*K*E*(∑'k:ℕ,Z k):=by
  intro u x t w ht H Z E K
  constructor
  · exact actualPalmBallisticPreservingPolynomialGlobalBound D lam T q α ρ 8 _ (by finiteness) hlam hT hα (by norm_num;exact hq) (by linarith)
      hρ hρ1 p hp hpos hx hy v (fun _=>actualPhysicalPinnedAnchorForm ρ j) (fun k u c hu hc=>actualBallisticPinnedAnchorFormPolynomial k ρ j hj u c hu hc) a ha
  · exact actualPalmBallisticPreservingPolynomialGlobalBound D lam T q α ρ 2 _ (by finiteness) hlam hT hα (by norm_num;linarith) (by linarith)
      hρ hρ1 p hp hpos hx hy v (fun _=>actualMeanConveyorRemainderForm) (fun k u c hu hc=>actualMeanConveyorPolynomialPair k u c hu hc) a ha

#print axioms actualMeanConveyorPolynomialPair
#print axioms actualPalmBallisticPinnedMeanGlobalBound
end
end ASEPTwoPin
