import ASEPActualPalmDirectedPreservingFiber
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberMultiplier (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (B:Finset Site) (hc:B.card=n):
    ∀ᵐ z:UnitTorus2 ∂volume,
      actualReferenceFiberOfSpectrum n hn (actualPhysicalBoundedMultiplier n hn p hp hb f hf)
        (actualPhysicalBoundedMultiplierL2 n hn p hp hb f hf) z B=
      (p z:ℂ)*actualReferenceFiberOfSpectrum n hn f hf z B:=by
  let B0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [hc])⟩,hc⟩
  let q:=actualJointOrbitEquiv n B0
  filter_upwards [actualPhysicalBoundedSpectrum_ae n hn p hp hb f hf q.1] with z hz
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  rw [dif_pos hc,dif_pos hc]
  change mFourier _ z*jointMomentumSpectrum (physicalJointSeq n (actualPhysicalBoundedMultiplier n hn p hp hb f hf) _ q.1) z=
    (p z:ℂ)*(mFourier _ z*jointMomentumSpectrum (physicalJointSeq n f hf q.1) z)
  rw [hz];ring

theorem actualReferenceFiberCoefficientExact (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card=n)
    (h:∀ᵐ z:UnitTorus2 ∂volume,actualReferenceFiberOfSpectrum n hn f hf z B=actualReferenceFiberOfSpectrum n hn g hg z B):
    f B=g B:=by
  have H:(jointMomentumSpectrum (jointLineSeq n hn B hc f hf):UnitTorus2→ℂ)=ᵐ[volume]
      (jointMomentumSpectrum (jointLineSeq n hn B hc g hg):UnitTorus2→ℂ):=by
    filter_upwards [h,actualReferenceSpectrum_line n hn f hf B hc,actualReferenceSpectrum_line n hn g hg B hc] with z h1 h2 h3
    rw [h2,h3,h1]
  have eq:jointMomentumSpectrum (jointLineSeq n hn B hc f hf)=jointMomentumSpectrum (jointLineSeq n hn B hc g hg):=Lp.ext H
  have eq':jointLineSeq n hn B hc f hf=jointLineSeq n hn B hc g hg:=by
    exact mFourierBasis.repr.symm.injective eq
  have H0:=congrArg (fun u:JointOrbitSeq=>u 0) eq'
  change jointLineSeq n hn B hc f hf 0=jointLineSeq n hn B hc g hg 0 at H0
  rwa [jointLineSeq_val,jointLineSeq_val,jointShiftCloud_zero'] at H0

theorem actualDirectedPreserveKernelCutoffCommute (v:Site) (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    actualPhysicalBoundedMultiplier n hn p hp hb (actualDirectedPreserveKernel v n f) (actualDirectedPreserveKernelL2 v n f hf)=
      actualDirectedPreserveKernel v n (actualPhysicalBoundedMultiplier n hn p hp hb f hf):=by
  let F:=actualPhysicalBoundedMultiplier n hn p hp hb f hf
  let hF:=actualPhysicalBoundedMultiplierL2 n hn p hp hb f hf
  let K:=actualDirectedPreserveKernel v n f
  let hK:=actualDirectedPreserveKernelL2 v n f hf
  funext B
  by_cases hc:B.card=n
  · apply actualReferenceFiberCoefficientExact n hn _ _ (actualPhysicalBoundedMultiplierL2 n hn p hp hb K hK) (actualDirectedPreserveKernelL2 v n F hF) B hc
    have h1:=actualReferenceFiberMultiplier n hn p hp hb K hK B hc
    have h2:=actualDirectedPreserveKernelFiber v n hn B hc f hf
    have h3:=actualDirectedPreserveKernelFiber v n hn B hc F hF
    have h4:∀ᵐ z:UnitTorus2 ∂volume,∀A:Finset Site,A.card=n→
        actualReferenceFiberOfSpectrum n hn F hF z A=(p z:ℂ)*actualReferenceFiberOfSpectrum n hn f hf z A:=by
      rw [ae_all_iff];intro A
      by_cases hA:A.card=n
      · filter_upwards [actualReferenceFiberMultiplier n hn p hp hb f hf A hA] with z hz;exact fun _=>hz
      · exact Eventually.of_forall (fun _ h=>False.elim (hA h))
    filter_upwards [h1,h2,h3,h4] with z h1z h2z h3z h4z
    rw [h1z,h2z,h3z]
    unfold actualDirectedPreserveKernel
    rw [if_pos hc,if_pos hc,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro e he
    rw [h4z B hc,h4z (swapSet e.1 e.2 B) ((swapSet_card _ _ _).trans hc)]
    ring
  · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B hc,actualDirectedPreserveKernelHomogeneous _ _ _ B hc]

#print axioms actualDirectedPreserveKernelCutoffCommute
end
end ASEPTwoPin
