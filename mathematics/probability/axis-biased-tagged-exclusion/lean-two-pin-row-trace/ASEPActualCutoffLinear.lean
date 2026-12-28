import ASEPActualVacancyHighFullIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBoundedTorusMultiplier_scale (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (c:ℂ) (g:TorusL2):
    actualBoundedTorusMultiplier p hp hb (c•g)=c•actualBoundedTorusMultiplier p hp hb g:=by
  apply Lp.ext
  filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (c•g),actualBoundedTorusMultiplier_ae p hp hb g,
    Lp.coeFn_smul c g,Lp.coeFn_smul c (actualBoundedTorusMultiplier p hp hb g)] with z h1 h2 h3 h4
  rw [h1,h3,Pi.smul_apply,h4,Pi.smul_apply,h2,smul_eq_mul,smul_eq_mul]
  ring

theorem actualBoundedJointMultiplier_scale (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (c:ℂ) (g:JointOrbitSeq):
    actualBoundedJointMultiplier p hp hb (c•g)=c•actualBoundedJointMultiplier p hp hb g:=by
  unfold actualBoundedJointMultiplier jointSpectrumToOrbit jointMomentumSpectrum
  rw [map_smul,actualBoundedTorusMultiplier_scale,map_smul]

theorem actualPhysicalBoundedMultiplier_scale (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (c:ℂ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBoundedMultiplier n hn p hp hb (fun B=>c*g B) (actualL2_scale c g hg)=
      (fun B=>c*actualPhysicalBoundedMultiplier n hn p hp hb g hg B):=by
  funext B
  by_cases h:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [h])⟩,h⟩
    let q:=actualJointOrbitEquiv n A0
    have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    have hseq:physicalJointSeq n (fun B=>c*g B) (actualL2_scale c g hg) q.1=c•physicalJointSeq n g hg q.1:=by
      apply lp.ext;funext a
      rw [lp.coeFn_smul,Pi.smul_apply]
      rfl
    rw [←he,actualPhysicalBoundedMultiplier_orbit,actualPhysicalBoundedMultiplier_orbit,hseq,actualBoundedJointMultiplier_scale,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B h,actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B h,mul_zero]

theorem actualDegreeBoundedCutoff_scale (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (c:ℂ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeBoundedCutoff n p hp hb (fun B=>c*g B) (actualL2_scale c g hg)=
      (fun B=>c*actualDegreeBoundedCutoff n p hp hb g hg B):=by
  unfold actualDegreeBoundedCutoff
  split_ifs
  · exact actualPhysicalBoundedMultiplier_scale _ _ _ _ _ _ _ _
  · rfl

#print axioms actualDegreeBoundedCutoff_scale
end
end ASEPTwoPin
