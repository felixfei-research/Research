import ASEPActualOriginFillMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def scalarJointSeq (r:Site→ℝ) (hr:∀ x,0≤r x) (hM:scalarSquareMass r≠⊤):JointOrbitSeq:=
  ⟨fun p=>(r (jointIndexEquiv p):ℂ),memℓp_gen (by
    have h:=ENNReal.summable_toReal hM
    simp only [ENNReal.toReal_pow,ENNReal.toReal_ofReal (hr _)] at h
    have H:=h.comp_injective jointIndexEquiv.injective
    convert H using 1
    funext p
    norm_num [Real.rpow_natCast,Complex.norm_real,abs_of_nonneg (hr _)])⟩

theorem scalarJointSqMass (r:Site→ℝ) (hr:∀ x,0≤r x) (hM:scalarSquareMass r≠⊤):
    ENNReal.ofReal (∑' p:Fin 2→ℤ,‖scalarJointSeq r hr hM p‖^2)=scalarSquareMass r:=by
  let u:=scalarJointSeq r hr hM
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable u)]
  unfold scalarSquareMass
  have he:∀ p:Fin 2→ℤ,ENNReal.ofReal (‖u p‖^2)=ENNReal.ofReal (r (jointIndexEquiv p))^2:=by
    intro p;change ENNReal.ofReal (‖(r (jointIndexEquiv p):ℂ)‖^2)=_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr _),ENNReal.ofReal_pow (hr _) 2]
  simp_rw [he]
  exact jointIndexEquiv.tsum_eq (fun p=>ENNReal.ofReal (r p)^2)

def actualAxisMomentumDiff (k:Fin 2→ℤ) (u:JointOrbitSeq):JointOrbitSeq:=actualJointShift k u-u

theorem scalarAxisFourierEnergy (k:Fin 2→ℤ) (u:JointOrbitSeq):
    (∫ z:UnitTorus2,‖mFourier k z-1‖^2*‖jointMomentumSpectrum u z‖^2)=
      ∑' p:Fin 2→ℤ,‖u (p-k)-u p‖^2:=by
  let w:=actualAxisMomentumDiff k u
  have h:=jointSpectrumParseval w
  have hval:∀ p:Fin 2→ℤ,w p=u (p-k)-u p:=by
    intro p;change actualJointShift k u p-u p=_
    rw [actualJointShift_val]
  have hspec:jointMomentumSpectrum w=jointSpectralShift k (jointMomentumSpectrum u)-jointMomentumSpectrum u:=by
    unfold w actualAxisMomentumDiff
    change mFourierBasis.repr.symm (actualJointShift k u-u)=_
    rw [map_sub]
    change jointMomentumSpectrum (actualJointShift k u)-jointMomentumSpectrum u=_
    unfold actualJointShift
    rw [jointMomentumSpectrum_inverse]
  simp_rw [hval] at h
  rw [←h,hspec]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (jointSpectralShift k (jointMomentumSpectrum u)) (jointMomentumSpectrum u),
    jointSpectralShift_ae k (jointMomentumSpectrum u)] with z hz hz'
  rw [hz,Pi.sub_apply,hz',show mFourier k z*jointMomentumSpectrum u z-jointMomentumSpectrum u z=(mFourier k z-1)*jointMomentumSpectrum u z by ring,norm_mul,mul_pow]

#print axioms scalarJointSqMass
#print axioms scalarAxisFourierEnergy
end
end ASEPTwoPin
