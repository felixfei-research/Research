import ASEPActualVacancyLowInputCommutator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBoundedJointMultiplierConstantOnSupport (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (q:ℝ) (u:JointOrbitSeq) (h:∀ᵐ z:UnitTorus2 ∂volume,p z=q∨jointMomentumSpectrum u z=0):
    actualBoundedJointMultiplier p hp hb u=(q:ℂ) • u:=by
  have he:actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum u)=(q:ℂ) • jointMomentumSpectrum u:=by
    apply Lp.ext
    filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum u),Lp.coeFn_smul (q:ℂ) (jointMomentumSpectrum u),h] with z hz hsmul hs
    rw [hz,hsmul,Pi.smul_apply,smul_eq_mul]
    rcases hs with hs|hs
    · rw [hs]
    · rw [hs,mul_zero,mul_zero]
  unfold actualBoundedJointMultiplier
  rw [he]
  unfold jointSpectrumToOrbit
  rw [map_smul]
  change (q:ℂ) • jointSpectrumToOrbit (jointMomentumSpectrum u)=(q:ℂ) • u
  rw [jointSpectrumToOrbit_inverse]

theorem actualCutoffHighScalarIdentity (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C) (n:ℕ) (hn:0<n) (r:ℝ)
    (hr:C*actualVacancyCutoffDelta γ c n≤r)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠n→g B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let H:=actualHighDegreeOutput n r g hg
    let hH:=actualHighDegreeOutput_l2 n r g hg
    actualPhysicalBoundedMultiplier n hn p hp hb H hH=
      (fun B=>(actualDoubleLogCutoff χ1 χ2 γ 0 R n:ℂ)*H B):=by
  intro p hp hb H hH
  have he:H=actualPhysicalHighProjection n hn r g hg:=by unfold H actualHighDegreeOutput actualPhysicalHighProjection;rw [dif_pos hn]
  funext B
  by_cases hbcard:B.card=n
  · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [hbcard])⟩,hbcard⟩
    let q:=actualJointOrbitEquiv n A0
    have hshift:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
      change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
      change ((actualJointOrbitEquiv n).symm q).val.val=B
      rw [Equiv.symm_apply_apply]
    have hu:∀ᵐ z:UnitTorus2 ∂volume,p z=actualDoubleLogCutoff χ1 χ2 γ 0 R n ∨ jointMomentumSpectrum (physicalJointSeq n H hH q.1) z=0:=by
      have hs:∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<r→jointMomentumSpectrum (physicalJointSeq n H hH q.1) z=0:=by
        have hh:=actualPhysicalHighProjection_support n hn r g hg q.1
        have heq:physicalJointSeq n H hH q.1=physicalJointSeq n (actualPhysicalHighProjection n hn r g hg) (actualPhysicalHighProjectionL2 n hn r g hg) q.1:=by
          apply lp.ext;funext k;change H (jointPhysicalShift q.1 k)=_;rw [he];rfl
        rwa [heq]
      filter_upwards [hs] with z hz
      by_cases hlt:physicalMomentumRadius z<r
      · exact Or.inr (hz hlt)
      · have hpos:0<physicalMomentumRadius z:=(mul_pos hC (actualVacancyCutoffDelta_pos γ c n)).trans_le (hr.trans (le_of_not_gt hlt))
        apply Or.inl
        unfold p actualCutoffTorusSymbol
        simp only [hn.ne',if_false,hpos.ne']
        exact actualCutoffScalarOnHighRadius χ1 χ2 γ c C R (physicalMomentumRadius z) hc hC hpos n (hr.trans (le_of_not_gt hlt))
    rw [←hshift,actualPhysicalBoundedMultiplier_orbit,actualBoundedJointMultiplierConstantOnSupport _ _ _ _ _ hu,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    rfl
  · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ B hbcard]
    have hh:H B=0:=by rw [he];unfold actualPhysicalHighProjection;rw [hcard _ hbcard,actualPhysicalBallProjection_homogeneous n hn r g hg B hbcard,sub_self]
    simp [hh]

#print axioms actualBoundedJointMultiplierConstantOnSupport
#print axioms actualCutoffHighScalarIdentity
end
end ASEPTwoPin
