import ASEPActualPalmBallisticTrueTestEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceInverseHomogeneous (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a) (u:GlobalCloudL2)
    (hu:∀B,B.card≠n→u B=0):
    ∀B,B.card≠n→actualReferenceResolventInverse n lam a hlam ha u B=0:=by
  intro B hB
  let g:=actualReferenceResolventInverse n lam a hlam ha u
  have he:actualReferenceResolventOperator n lam a g=u:=by
    change (actualReferenceResolventOperator n lam a*actualReferenceResolventInverse n lam a hlam ha) u=u
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  have hb:=congrArg (fun f:GlobalCloudL2=>f B) he
  change ((actualReferenceResolventOperator n lam a) g) B=u B at hb
  unfold actualReferenceResolventOperator at hb
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hb
  change (lam:ℂ)*g B+(a:ℂ)*actualReferenceQ0 n g B=u B at hb
  rw [hu B hB,actualReferenceQ0,if_neg hB,mul_zero,add_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_left (by exact_mod_cast hlam.ne')

set_option maxHeartbeats 1200000 in
theorem actualReferenceInverseAuxIntegralBound (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    (∫⁻z:UnitTorus2,ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam t
       (actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z)))≤
       ENNReal.ofReal (lam⁻¹*‖u‖^2):=by
  intro inv
  have hInv:∀B,B.card≠n→inv B=0:=actualReferenceInverseHomogeneous n lam (t/2) hlam (by positivity) u hu
  have he:actualReferenceResolventOperator n lam (t/2) inv=u:=by
    have e:=congrArg (fun R:ASEPReferenceEnd=>R u) (actualReferenceResolvent_mul_inverse n lam (t/2) hlam (by positivity))
    exact e
  have hForm:actualReferenceResolventForm n lam (t/2) inv inv=(inner ℂ inv u).re:=by unfold actualReferenceResolventForm;rw [he]
  rw [actualReferenceFiberAuxEnergyIntegral n hn lam t hlam.le (by linarith) inv,actualPalmHomogeneousMassExact n inv hInv]
  have hQ:2*(inner ℂ inv (actualReferenceQ0Operator n inv)).re=(complexExchangeEnergy n inv).toReal:=actualReferenceQ0Inner_energy n inv
  have hQn:0≤(inner ℂ inv (actualReferenceQ0Operator n inv)).re:=actualReferenceQ0Operator_positive n inv
  have hE:complexExchangeEnergy n inv=ENNReal.ofReal (2*(inner ℂ inv (actualReferenceQ0Operator n inv)).re):=by
    rw [hQ,ENNReal.ofReal_toReal (actualPalmReferenceEnergyFinite n inv)]
  rw [hE,←ENNReal.ofReal_mul hlam.le,←ENNReal.ofReal_mul (by linarith:0≤t/4),←ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [actualReferenceResolventForm_diag] at hForm
  have hh:lam*‖inv‖^2+t/4*(2*(inner ℂ inv (actualReferenceQ0Operator n inv)).re)=(inner ℂ inv u).re:=by linarith only [hForm]
  rw [hh]
  apply ENNReal.ofReal_le_ofReal
  have hN:‖inv‖≤lam⁻¹*‖u‖:=by
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (actualReferenceResolventInverse_norm n lam (t/2) hlam (by positivity)) (norm_nonneg _))
  calc
    _≤‖inv‖*‖u‖:=(Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _≤(lam⁻¹*‖u‖)*‖u‖:=mul_le_mul_of_nonneg_right hN (norm_nonneg _)
    _=_:=by ring

#print axioms actualReferenceInverseHomogeneous
#print axioms actualReferenceInverseAuxIntegralBound
end
end ASEPTwoPin
