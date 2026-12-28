import ASEPActualVacancyCutoffTrueConvergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualCutoffTorusSymbol_sq (χ1 χ2:ℝ→ℝ) (γ c C R:ℝ) (n:ℕ) (z:UnitTorus2):
    actualCutoffTorusSymbol (fun x=>χ1 x^2) (fun x=>χ2 x^2) γ c C R n z=
      actualCutoffTorusSymbol χ1 χ2 γ c C R n z^2:=by
  unfold actualCutoffTorusSymbol
  split_ifs
  · norm_num
  · norm_num
  · unfold actualDoubleLogCutoff;ring

theorem actualBoundedTorusMultiplier_sq (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (u:TorusL2):
    actualBoundedTorusMultiplier p hp hb (actualBoundedTorusMultiplier p hp hb u)=
      actualBoundedTorusMultiplier (fun z=>p z^2) (hp.pow_const 2) (fun z=>⟨sq_nonneg _,by nlinarith [(hb z).1,(hb z).2,mul_nonneg (hb z).1 (sub_nonneg.mpr (hb z).2)]⟩) u:=by
  apply Lp.ext
  filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (actualBoundedTorusMultiplier p hp hb u),
    actualBoundedTorusMultiplier_ae p hp hb u,
    actualBoundedTorusMultiplier_ae (fun z=>p z^2) (hp.pow_const 2) (fun z=>⟨sq_nonneg _,by nlinarith [(hb z).1,(hb z).2,mul_nonneg (hb z).1 (sub_nonneg.mpr (hb z).2)]⟩) u] with z h1 h2 h3
  rw [h1,h2,h3,Complex.ofReal_pow]
  ring

theorem actualBoundedJointMultiplier_sq (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (u:JointOrbitSeq):
    actualBoundedJointMultiplier p hp hb (actualBoundedJointMultiplier p hp hb u)=
      actualBoundedJointMultiplier (fun z=>p z^2) (hp.pow_const 2) (fun z=>⟨sq_nonneg _,by nlinarith [(hb z).1,(hb z).2,mul_nonneg (hb z).1 (sub_nonneg.mpr (hb z).2)]⟩) u:=by
  unfold actualBoundedJointMultiplier
  rw [jointMomentumSpectrum_inverse,actualBoundedTorusMultiplier_sq]

theorem actualDegreeBoundedCutoff_sq (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeBoundedCutoff n p hp hb (actualDegreeBoundedCutoff n p hp hb g hg) (actualDegreeBoundedCutoffL2 n p hp hb g hg)=
      actualDegreeBoundedCutoff n (fun z=>p z^2) (hp.pow_const 2) (fun z=>⟨sq_nonneg _,by nlinarith [(hb z).1,(hb z).2,mul_nonneg (hb z).1 (sub_nonneg.mpr (hb z).2)]⟩) g hg:=by
  by_cases hn:0<n
  · simp only [actualDegreeBoundedCutoff,hn,dif_pos]
    funext B
    by_cases h:B.card=n
    · let A0:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rwa [h])⟩,h⟩
      let q:=actualJointOrbitEquiv n A0
      have he:jointPhysicalShift q.1 (jointIndexEquiv.symm (q.2))=B:=by
        change ((actualJointOrbitEquiv n).symm (q.1,q.2)).val.val=B
        change ((actualJointOrbitEquiv n).symm q).val.val=B
        rw [Equiv.symm_apply_apply]
      rw [←he,actualPhysicalBoundedMultiplier_orbit]
      simp only [hn,dif_pos]
      rw [actualPhysicalBoundedMultiplierJointSeq,actualBoundedJointMultiplier_sq,actualPhysicalBoundedMultiplier_orbit]
    · rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ h,actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ h]
  · simp [actualDegreeBoundedCutoff,hn]

theorem actualCutoffSquaredLip (χ:ℝ→ℝ) (hB:∀x,0≤χ x∧χ x≤1) (M:ℝ) (hM:0≤M)
    (hLip:∀x y,|χ x-χ y|≤M*|x-y|) (x y:ℝ):
    |χ x^2-χ y^2|≤(2*M)*|x-y|:=by
  have he:χ x^2-χ y^2=(χ x-χ y)*(χ x+χ y):=by ring
  rw [he,abs_mul,abs_of_nonneg (add_nonneg (hB x).1 (hB y).1)]
  calc
    _≤(M*|x-y|)*2:=mul_le_mul (hLip x y) (by linarith [(hB x).2,(hB y).2]) (add_nonneg (hB x).1 (hB y).1) (mul_nonneg hM (abs_nonneg _))
    _=_:=by ring

#print axioms actualDegreeBoundedCutoff_sq
#print axioms actualCutoffSquaredLip
end
end ASEPTwoPin
