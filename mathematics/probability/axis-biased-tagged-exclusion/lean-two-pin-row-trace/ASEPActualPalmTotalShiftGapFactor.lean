import ASEPActualPalmTotalShiftSpectrum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
local instance (priority:=10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 3500000

theorem actualPalmHomogeneousOrbitExt (n:ℕ) (hn:0<n) (u v:GlobalCloudL2)
    (hu:∀B,B.card≠n→u B=0) (hv:∀B,B.card≠n→v B=0)
    (h:∀A:JointDegreeRep n,physicalJointSeq n u (actualReferenceVecL2 u) A=physicalJointSeq n v (actualReferenceVecL2 v) A):u=v:=by
  apply lp.ext;funext B
  by_cases hc:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [hc])⟩,hc⟩
    let q:=actualJointOrbitEquiv n A0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm q.2)=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    rw [←he]
    exact congrArg (fun x:JointOrbitSeq=>x (jointIndexEquiv.symm q.2)) (h q.1)
  · rw [hu _ hc,hv _ hc]

theorem actualPalmFixedCutoffScaleOrbit (n:ℕ) (hn:0<n) (c:ℂ) (p:UnitTorus2→ℝ)
    (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:GlobalCloudL2) (A:JointDegreeRep n):
    ∀ᵐ z:UnitTorus2 ∂volume,jointMomentumSpectrum (physicalJointSeq n (c • actualFixedCutoffLp n hn p hp hb u:GlobalCloudL2) (actualReferenceVecL2 _) A) z=
      c*(p z:ℂ)*jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z:=by
  let U:=actualFixedCutoffLp n hn p hp hb u
  have he:physicalJointSeq n (c • U:GlobalCloudL2) (actualReferenceVecL2 _) A=c • physicalJointSeq n U (actualReferenceVecL2 U) A:=by
    apply lp.ext;funext k
    change (c • U:GlobalCloudL2) (jointPhysicalShift A k)=_
    rw [lp.coeFn_smul]
    rfl
  rw [show c • actualFixedCutoffLp n hn p hp hb u=c • U by rfl,he]
  unfold jointMomentumSpectrum
  rw [map_smul]
  change ∀ᵐ z:UnitTorus2 ∂volume,(c • jointMomentumSpectrum (physicalJointSeq n U (actualReferenceVecL2 U) A):TorusL2) z=
    c*(p z:ℂ)*jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z
  filter_upwards [Lp.coeFn_smul c (jointMomentumSpectrum (physicalJointSeq n U (actualReferenceVecL2 U) A)),
    actualPhysicalBoundedSpectrum_ae n hn p hp hb u (actualReferenceVecL2 u) A] with z h1 h2
  change jointMomentumSpectrum (physicalJointSeq n U (actualReferenceVecL2 U) A) z=_ at h2
  rw [h1,Pi.smul_apply,smul_eq_mul,h2]
  ring

theorem actualPalmFixedCutoffGapFactor (n:ℕ) (hn:0<n) (δ:ℝ) (hδ:0<δ)
    (q:UnitTorus2→ℝ) (hq:Measurable q) (hb:∀z,0≤q z∧q z≤1)
    (hgap:∀z,q z≠0→δ≤physicalMomentumRadius z) (u:GlobalCloudL2):
    let C:=Real.pi^2/(4*δ^2)
    let p:=fun z=>q z/(C*scalarTorusSymbol z)
    ∃hp:Measurable p,∃hB:∀z,0≤p z∧p z≤1,
    actualPalmTotalShiftLaplacian ((C:ℂ) • actualFixedCutoffLp n hn p hp hB u)=actualFixedCutoffLp n hn q hq hb u:=by
  intro C p
  have hC:0<C:=by unfold C;positivity
  have hp:Measurable p:=hq.div (measurable_const.mul scalarTorusSymbol_continuous.measurable)
  have hlow(z:UnitTorus2)(hz:q z≠0):1≤C*scalarTorusSymbol z:=by
    have H:δ^2≤(physicalMomentumRadius z)^2:=(sq_le_sq₀ hδ.le (Real.sqrt_nonneg _)).2 (hgap z hz)
    have h:4/Real.pi^2*δ^2≤scalarTorusSymbol z:=(mul_le_mul_of_nonneg_left H (by positivity)).trans (actualScalarSymbolRadiusBounds z).1
    apply (show 1=C*(4/Real.pi^2*δ^2) by unfold C;field_simp).trans_le
    exact mul_le_mul_of_nonneg_left h hC.le
  have hB:∀z,0≤p z∧p z≤1:=by
    intro z
    by_cases hz:q z=0
    · simp [p,hz]
    · have hs:0<C*scalarTorusSymbol z:=lt_of_lt_of_le zero_lt_one (hlow z hz)
      exact ⟨div_nonneg (hb z).1 hs.le,(div_le_one hs).2 ((hb z).2.trans (hlow z hz))⟩
  have hfactor(z:UnitTorus2):(scalarTorusSymbol z)*C*p z=q z:=by
    by_cases hz:q z=0
    · simp [p,hz]
    · have hs:0<C*scalarTorusSymbol z:=lt_of_lt_of_le zero_lt_one (hlow z hz)
      unfold p
      rw [mul_comm (scalarTorusSymbol z) C,mul_div_cancel₀ _ hs.ne']
  let U:GlobalCloudL2:=(C:ℂ) • actualFixedCutoffLp n hn p hp hB u
  let V:=actualFixedCutoffLp n hn q hq hb u
  have hU:∀B,B.card≠n→U B=0:=by
    intro B h
    unfold U
    rw [lp.coeFn_smul,Pi.smul_apply,actualFixedCutoffLpHomogeneous _ _ _ _ _ _ _ h,smul_zero]
  refine ⟨hp,hB,?_⟩
  change actualPalmTotalShiftLaplacian U=V
  apply actualPalmHomogeneousOrbitExt n hn _ _ (actualPalmTotalShiftLaplacianHomogeneous n U hU) (actualFixedCutoffLpHomogeneous _ _ _ _ _ _)
  intro A
  apply (show Function.Injective (jointMomentumSpectrum) from Function.LeftInverse.injective jointSpectrumToOrbit_inverse)
  apply Lp.ext
  filter_upwards [actualPalmTotalShiftLaplacianOrbitSpectrum n U A,actualPalmFixedCutoffScaleOrbit n hn (C:ℂ) p hp hB u A,
    actualPhysicalBoundedSpectrum_ae n hn q hq hb u (actualReferenceVecL2 u) A] with z h1 h2 h3
  change jointMomentumSpectrum (physicalJointSeq n U (actualReferenceVecL2 U) A) z=_ at h2
  change jointMomentumSpectrum (physicalJointSeq n V (actualReferenceVecL2 V) A) z=_ at h3
  rw [h1,h2,h3]
  rw [←mul_assoc,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,hfactor]

#print axioms actualPalmHomogeneousOrbitExt
#print axioms actualPalmFixedCutoffScaleOrbit
#print axioms actualPalmFixedCutoffGapFactor
end
end ASEPTwoPin
