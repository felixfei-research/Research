import ASEPActualVacancyHighLowStrongActual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBoundedTorusMultiplier_sub (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (f g:TorusL2):
    actualBoundedTorusMultiplier p hp hb (f-g)=actualBoundedTorusMultiplier p hp hb f-actualBoundedTorusMultiplier p hp hb g:=by
  apply Lp.ext
  filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (f-g),actualBoundedTorusMultiplier_ae p hp hb f,
    actualBoundedTorusMultiplier_ae p hp hb g,Lp.coeFn_sub f g,
    Lp.coeFn_sub (actualBoundedTorusMultiplier p hp hb f) (actualBoundedTorusMultiplier p hp hb g)] with z h1 h2 h3 h4 h5
  rw [h1,h4,Pi.sub_apply,h5,Pi.sub_apply,h2,h3,mul_sub]

theorem actualBoundedJointMultiplier_sub (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (f g:JointOrbitSeq):
    actualBoundedJointMultiplier p hp hb (f-g)=actualBoundedJointMultiplier p hp hb f-actualBoundedJointMultiplier p hp hb g:=by
  unfold actualBoundedJointMultiplier jointSpectrumToOrbit jointMomentumSpectrum
  rw [map_sub,actualBoundedTorusMultiplier_sub,map_sub]

theorem actualPhysicalBoundedMultiplier_sub (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBoundedMultiplier n hn p hp hb (fun B=>f B-g B) (actualL2_sub f g hf hg)=
      (fun B=>actualPhysicalBoundedMultiplier n hn p hp hb f hf B-actualPhysicalBoundedMultiplier n hn p hp hb g hg B):=by
  funext B
  by_cases h:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [h])⟩,h⟩
    let q:=actualJointOrbitEquiv n A0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    rw [←he,actualPhysicalBoundedMultiplier_orbit,actualPhysicalBoundedMultiplier_orbit,actualPhysicalBoundedMultiplier_orbit,
      physicalJointSeq_sub,actualBoundedJointMultiplier_sub,lp.coeFn_sub,Pi.sub_apply]
  · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B h,actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B h,
      actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B h,sub_self]

theorem actualDegreeBoundedCutoff_sub (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeBoundedCutoff n p hp hb (fun B=>f B-g B) (actualL2_sub f g hf hg)=
      (fun B=>actualDegreeBoundedCutoff n p hp hb f hf B-actualDegreeBoundedCutoff n p hp hb g hg B):=by
  unfold actualDegreeBoundedCutoff
  split_ifs
  · exact actualPhysicalBoundedMultiplier_sub _ _ _ _ _ _ _ _ _
  · rfl

theorem actualHighDegreeOutput_eq_subLow (n:ℕ) (r:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualHighDegreeOutput n r g hg=(fun B=>g B-actualLowOutputBlock n r g hg B):=by
  unfold actualHighDegreeOutput actualLowOutputBlock
  split_ifs
  · rfl
  · funext B;simp

theorem actualHighDegreeBoundedCommutation (n:ℕ) (r:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualHighDegreeOutput n r (actualDegreeBoundedCutoff n p hp hb g hg) (actualDegreeBoundedCutoffL2 n p hp hb g hg)=
      actualDegreeBoundedCutoff n p hp hb (actualHighDegreeOutput n r g hg) (actualHighDegreeOutput_l2 n r g hg):=by
  have he:=actualHighDegreeOutput_eq_subLow n r g hg
  have hc:∀ (f z:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hz:Summable fun B=>‖z B‖^2),f=z→actualDegreeBoundedCutoff n p hp hb f hf=actualDegreeBoundedCutoff n p hp hb z hz:=by intro f z hf hz h;subst z;rfl
  rw [hc _ _ _ (actualL2_sub _ _ hg (actualLowOutputBlockL2 n r g hg)) he]
  rw [actualDegreeBoundedCutoff_sub n p hp hb g (actualLowOutputBlock n r g hg) hg (actualLowOutputBlockL2 n r g hg)]
  rw [actualHighDegreeOutput_eq_subLow,actualLowOutputBlockBoundedCommute]

#print axioms actualPhysicalBoundedMultiplier_sub
#print axioms actualHighDegreeBoundedCommutation
end
end ASEPTwoPin
