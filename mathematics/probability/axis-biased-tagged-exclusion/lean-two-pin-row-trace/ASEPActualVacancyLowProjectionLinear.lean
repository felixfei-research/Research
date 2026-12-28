import ASEPActualVacancyLowOutputCommutatorStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallSpectrumScale (r:ℝ) (c:ℂ) (v:TorusL2):
    ballSpectrum r (c•v)=c•ballSpectrum r v:=by
  apply Lp.ext
  filter_upwards [ballSpectrum_ae r (c•v),ballSpectrum_ae r v,Lp.coeFn_smul c v,Lp.coeFn_smul c (ballSpectrum r v)] with z h1 h2 h3 h4
  rw [h1,h4,Pi.smul_apply]
  by_cases h:z∈actualMomentumBall r
  · rw [Set.indicator_of_mem h,h3,Pi.smul_apply,h2,Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h,h2,Set.indicator_of_notMem h,smul_zero]

theorem actualJointBallScale (r:ℝ) (c:ℂ) (u:JointOrbitSeq):
    actualJointBallProjection r (c•u)=c•actualJointBallProjection r u:=by
  unfold actualJointBallProjection jointMomentumSpectrum jointSpectrumToOrbit
  rw [map_smul,actualBallSpectrumScale,map_smul]

theorem actualPhysicalBallProjectionScale (n:ℕ) (hn:0<n) (r:ℝ) (c:ℂ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPhysicalBallProjection n hn r (fun B=>c*g B) (actualL2_scale c g hg)=
      (fun B=>c*actualPhysicalBallProjection n hn r g hg B):=by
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
    rw [←he,actualPhysicalBallProjection_orbit,actualPhysicalBallProjection_orbit,hseq,actualJointBallScale,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  · rw [actualPhysicalBallProjection_homogeneous _ _ _ _ _ B h,actualPhysicalBallProjection_homogeneous _ _ _ _ _ B h,mul_zero]

theorem actualLowOutputBlock_sub (n:ℕ) (r:ℝ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualLowOutputBlock n r (fun B=>f B-g B) (actualL2_sub f g hf hg)=
      (fun B=>actualLowOutputBlock n r f hf B-actualLowOutputBlock n r g hg B):=by
  unfold actualLowOutputBlock
  split_ifs with hn
  · exact actualPhysicalBallProjection_sub _ _ _ _ _ _ _
  · rfl

theorem actualLowOutputBlock_scale (n:ℕ) (r:ℝ) (c:ℂ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualLowOutputBlock n r (fun B=>c*g B) (actualL2_scale c g hg)=
      (fun B=>c*actualLowOutputBlock n r g hg B):=by
  unfold actualLowOutputBlock
  split_ifs with hn
  · exact actualPhysicalBallProjectionScale _ _ _ _ _ _
  · rfl

theorem actualDegreeBoundedCutoffL2 (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualDegreeBoundedCutoff n p hp hb g hg B‖^2:=by
  unfold actualDegreeBoundedCutoff
  split_ifs
  · exact actualPhysicalBoundedMultiplierL2 _ _ _ _ _ _ _
  · exact hg

theorem actualLowOutputBlockBoundedCommute (n:ℕ) (r:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualLowOutputBlock n r (actualDegreeBoundedCutoff n p hp hb g hg) (actualDegreeBoundedCutoffL2 n p hp hb g hg)=
      actualDegreeBoundedCutoff n p hp hb (actualLowOutputBlock n r g hg) (actualLowOutputBlockL2 n r g hg):=by
  by_cases h:0<n
  · have hf:actualDegreeBoundedCutoff n p hp hb g hg=actualPhysicalBoundedMultiplier n h p hp hb g hg:=by unfold actualDegreeBoundedCutoff;rw [dif_pos h]
    have hl:actualLowOutputBlock n r g hg=actualPhysicalBallProjection n h r g hg:=by unfold actualLowOutputBlock;rw [dif_pos h]
    have hx:∀(f z:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hz:Summable fun B=>‖z B‖^2),f=z→actualLowOutputBlock n r f hf=actualLowOutputBlock n r z hz:=by intro f z hf hz he;subst z;rfl
    have hy:∀(f z:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hz:Summable fun B=>‖z B‖^2),f=z→actualDegreeBoundedCutoff n p hp hb f hf=actualDegreeBoundedCutoff n p hp hb z hz:=by intro f z hf hz he;subst z;rfl
    rw [hx _ _ _ (actualPhysicalBoundedMultiplierL2 n h p hp hb g hg) hf,
      hy _ _ _ (actualPhysicalBallL2 n h r g hg) hl]
    unfold actualLowOutputBlock actualDegreeBoundedCutoff
    rw [dif_pos h,dif_pos h]
    exact actualPhysicalBallBoundedCommutation n h r p hp hb g hg
  · simp only [actualLowOutputBlock,actualDegreeBoundedCutoff,dif_neg h]

#print axioms actualPhysicalBallProjectionScale
#print axioms actualLowOutputBlock_sub
#print axioms actualLowOutputBlockBoundedCommute
end
end ASEPTwoPin
