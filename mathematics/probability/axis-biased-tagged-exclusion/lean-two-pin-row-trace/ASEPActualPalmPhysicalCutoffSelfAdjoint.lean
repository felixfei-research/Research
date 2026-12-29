import ASEPActualPalmDirectedPreserveGlobalSkew
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointCutoffSelfAdjoint (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u v:JointOrbitSeq):
    inner ℂ u (actualBoundedJointMultiplier p hp hb v)=inner ℂ (actualBoundedJointMultiplier p hp hb u) v:=by
  rw [←LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm u (actualBoundedJointMultiplier p hp hb v),
      ←LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm (actualBoundedJointMultiplier p hp hb u) v]
  change inner ℂ (jointMomentumSpectrum u) (jointMomentumSpectrum (actualBoundedJointMultiplier p hp hb v))=
    inner ℂ (jointMomentumSpectrum (actualBoundedJointMultiplier p hp hb u)) (jointMomentumSpectrum v)
  simp only [actualBoundedJointMultiplier,jointMomentumSpectrum,jointSpectrumToOrbit,LinearIsometryEquiv.symm_apply_apply]
  simp only [L2.inner_def,RCLike.inner_apply]
  apply integral_congr_ae
  filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum u),
    actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum v)] with z hu hv
  change (actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum v)) z*star (jointMomentumSpectrum u z)=
    jointMomentumSpectrum v z*star ((actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum u)) z)
  rw [hu,hv,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem actualCloudInnerJoint (n:ℕ) (hn:0<n) (f g:GlobalCloudL2)
    (h:∀B,B.card≠n→star (f B)*g B=0):
    actualCylinderCoefficientInner f g=∑' A:JointDegreeRep n, inner ℂ
      (physicalJointSeq n f (by simpa using (lp.memℓp f).summable (by norm_num)) A)
      (physicalJointSeq n g (by simpa using (lp.memℓp g).summable (by norm_num)) A):=by
  let F:Finset Site→ℂ:=fun B=>star (f B)*g B
  have hs:Summable F:=actualGlobalCloudPairSummable f g
  have hsub:Function.support F⊆{B:Finset Site|B.card=n}:=by
    intro B hB;by_contra hh;exact hB (h B hh)
  unfold actualCylinderCoefficientInner
  change (∑' B,F B)=_
  rw [←tsum_subtype_eq_of_support_subset hsub]
  change (∑' B:{B:Finset Site//B.card=n},F B.val)=_
  rw [←(jointCloudIndexEquiv n hn).symm.tsum_eq (fun B:{B:Finset Site//B.card=n}=>F B.val)]
  have hsp:Summable fun q:JointDegreeRep n×(Fin 2→ℤ)=>F ((jointCloudIndexEquiv n hn).symm q).val:=
    hs.comp_injective (Subtype.val_injective.comp (jointCloudIndexEquiv n hn).symm.injective)
  rw [hsp.tsum_prod]
  apply tsum_congr;intro A
  rw [lp.inner_eq_tsum]
  apply tsum_congr;intro q
  simp only [RCLike.inner_apply]
  change star (f (jointPhysicalShift A q))*g (jointPhysicalShift A q)=_
  change _=g (jointPhysicalShift A q)*star (f (jointPhysicalShift A q))
  ring

theorem actualPhysicalCutoffSelfAdjoint (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (f g:GlobalCloudL2):
    actualCylinderCoefficientInner f (actualFixedCutoffLp n hn p hp hb g)=
      actualCylinderCoefficientInner (actualFixedCutoffLp n hn p hp hb f) g:=by
  rw [actualCloudInnerJoint n hn _ _ (fun B h=>by rw [actualFixedCutoffLpHomogeneous n hn p hp hb g B h,mul_zero]),
      actualCloudInnerJoint n hn _ _ (fun B h=>by rw [actualFixedCutoffLpHomogeneous n hn p hp hb f B h,star_zero,zero_mul])]
  apply tsum_congr;intro A
  have he (u:GlobalCloudL2):physicalJointSeq n (actualFixedCutoffLp n hn p hp hb u) (by simpa using (lp.memℓp (actualFixedCutoffLp n hn p hp hb u)).summable (by norm_num)) A=
      actualBoundedJointMultiplier p hp hb (physicalJointSeq n u (by simpa using (lp.memℓp u).summable (by norm_num)) A):=by
    apply lp.ext;funext q
    exact actualPhysicalBoundedMultiplier_orbit n hn p hp hb u _ A q
  rw [he g,he f,actualJointCutoffSelfAdjoint]

#print axioms actualPhysicalCutoffSelfAdjoint
end
end ASEPTwoPin
