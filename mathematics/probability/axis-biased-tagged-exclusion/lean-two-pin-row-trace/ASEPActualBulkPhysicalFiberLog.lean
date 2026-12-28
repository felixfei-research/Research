import ASEPActualBulkFiberCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBulkPhysicalFiberLog (n:ℕ) (K:ℝ×ℝ) (u:JointDegreeRep (n+1)→ℂ)
    (hK0:|K.1|≤Real.pi) (hK1:|K.2|≤Real.pi) (hK:0<K.1^2+K.2^2)
    (f:Finset Site→ℂ) (hf:actualFiberEnergy n f≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (hM:actualFiberMass (n+1) (actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤)
    (hE:actualFiberEnergy (n+1) (actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤):
    let g:=actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u
    ENNReal.ofReal (‖actualBulkFiberPair n v f g‖^2)≤
      ENNReal.ofReal (4400*((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/√(K.1^2+K.2^2)))*
        actualFiberEnergy (n+1) g*actualFiberEnergy n f:=by
  intro g
  have hp:=actualPhysicalPairLog (n+1) (by omega) K u hK0 hK1 hK hM hE v hv
  have hpf:actualFiberPairSq (n+1) g v≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) hp
  exact (actualBulkFiberPair_bound n v hv hvN f g hf hpf).trans (mul_le_mul_right' hp _)

#print axioms actualBulkPhysicalFiberLog
end
end ASEPTwoPin
