import ASEPActualBulkCutoffFiberBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualBulkReferenceCutoffBound (χ1 χ2:ℝ→ℝ) (M1 M2 γ c C R:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hfE:complexExchangeEnergy n f≠⊤) (hgE:complexExchangeEnergy (n+1) g≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v):
    ∀ᵐ z:UnitTorus2 ∂volume,
      let F:=actualReferenceFiberOfSpectrum n hn f hf z
      let G:=actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z
      let d:=actualCutoffTorusSymbol χ1 χ2 γ c C R (n+1) z-actualCutoffTorusSymbol χ1 χ2 γ c C R n z
      ENNReal.ofReal (‖(d:ℂ)*actualBulkFiberPair n v F G‖^2)≤
        ENNReal.ofReal (8800*(Real.log 3+1/γ+c+|Real.log C|+1)*((M1/2+M2)/R)^2)*
          actualFiberEnergy (n+1) G*actualFiberEnergy n F:=by
  filter_upwards [actualReferenceFiber_ae_finite n hn f hf hfE,actualReferenceFiber_ae_finite (n+1) (by omega) g hg hgE,actualReferencePrincipal_nonzero] with z hF hG hK
  intro F G d
  let K:ℝ×ℝ:=(-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))
  let u:=fun A:JointDegreeRep (n+1)=>jointMomentumSpectrum (physicalJointSeq (n+1) g hg A) z
  have hGid:G=actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u:=by
    unfold G actualReferenceFiberOfSpectrum
    simp_rw [negativeJointPhysicalCharacter]
    rfl
  have hK0:|K.1|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hK1:|K.2|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hKn:0<K.1^2+K.2^2:=by dsimp [K];simpa using hK
  have hρ:physicalMomentumRadius z=√(K.1^2+K.2^2):=by unfold physicalMomentumRadius K;simp
  have hpos:0<physicalMomentumRadius z:=by rw [hρ];exact Real.sqrt_pos.2 hKn
  have hd:d=actualDoubleLogCutoff χ1 χ2 γ (Real.log (C/√(K.1^2+K.2^2))/c) R (n+1)-
      actualDoubleLogCutoff χ1 χ2 γ (Real.log (C/√(K.1^2+K.2^2))/c) R n:=by
    unfold d actualCutoffTorusSymbol
    simp [hn.ne',(Real.sqrt_pos.2 hKn).ne',hρ]
  rw [hd]
  have hh:=actualBulkCutoffFiberBound χ1 χ2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 n hn K u hK0 hK1 hKn F hF.1 v hv hvN
    (by rw [←hGid];exact hG.2) (by rw [←hGid];exact hG.1)
  rw [←hGid] at hh
  exact hh

#print axioms actualBulkReferenceCutoffBound
end
end ASEPTwoPin
