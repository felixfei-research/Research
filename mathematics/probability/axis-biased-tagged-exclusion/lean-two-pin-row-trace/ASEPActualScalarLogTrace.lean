import ASEPActualScalarGreenPointTrace
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def greenLogFactor (lam:ℝ):ℝ:=1+Real.log (max 1 lam⁻¹)

theorem greenLogFactor_nonneg (lam:ℝ):0≤greenLogFactor lam:=by
  unfold greenLogFactor
  linarith [Real.log_nonneg (le_max_left (1:ℝ) lam⁻¹)]

theorem actualScalarWeightedLogTrace (lam:ℝ) (hlam:0<lam)
    (r:Site→ℝ) (hr:∀ x,0≤r x) (hM:scalarSquareMass r≠⊤) (x:Site):
    ENNReal.ofReal (r x)^2≤ENNReal.ofReal (greenLogFactor lam)*
      (ENNReal.ofReal lam*scalarSquareMass r+2*scalarDirectedEnergy r):=by
  let u:=scalarJointSeq r hr hM
  have hp:‖u (jointIndexEquiv.symm x)‖=r x:=by
    change ‖(r (jointIndexEquiv (jointIndexEquiv.symm x)):ℂ)‖=r x
    rw [Equiv.apply_symm_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr _)]
  have h:=actualGreenPointTrace lam hlam u (jointIndexEquiv.symm x)
  rw [hp] at h
  have hE:0≤∫ z:UnitTorus2,(lam+scalarTorusSymbol z)*‖jointMomentumSpectrum u z‖^2:=
      integral_nonneg (fun z=>mul_nonneg (add_nonneg hlam.le (scalarTorusSymbol_nonneg z)) (sq_nonneg _))
  have hh:=ENNReal.ofReal_le_ofReal h
  change ENNReal.ofReal (r x ^2)≤ENNReal.ofReal (greenLogFactor lam*(∫ z:UnitTorus2,(lam+scalarTorusSymbol z)*‖jointMomentumSpectrum u z‖^2)) at hh
  rw [ENNReal.ofReal_pow (hr _),ENNReal.ofReal_mul (greenLogFactor_nonneg lam)] at hh
  apply hh.trans
  apply mul_le_mul_left'
  simp_rw [add_mul]
  have hI:Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum u z‖^(2:ℝ≥0∞).toReal) volume:=
      (Lp.memLp (jointMomentumSpectrum u)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hI':Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum u z‖^2) volume:=by simpa using hI
  have hS:Integrable (fun z:UnitTorus2=>scalarTorusSymbol z*‖jointMomentumSpectrum u z‖^2) volume:=by
    unfold scalarTorusSymbol;simp_rw [add_mul]
    exact (scalarAxis_integrable _ u).add (scalarAxis_integrable _ u)
  rw [integral_add (hI'.const_mul lam) hS,integral_const_mul,ENNReal.ofReal_add
    (mul_nonneg hlam.le (integral_nonneg (fun _=>sq_nonneg _)))
    (integral_nonneg (fun z=>mul_nonneg (scalarTorusSymbol_nonneg z) (sq_nonneg _))),ENNReal.ofReal_mul hlam.le]
  rw [jointSpectrumParseval,scalarJointSqMass r hr hM]
  exact add_le_add le_rfl (scalarFourierSymbolEnergy r hr hM)

#print axioms actualScalarWeightedLogTrace
end
end ASEPTwoPin
