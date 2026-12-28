import ASEPActualDegreeOneTransportStrongEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDegreeOneTransportCorrector (lam ρ:ℝ) (v:Fin 2→ℝ) (F:UnitTorus2→ℂ) (z:UnitTorus2):ℂ:=
  actualDegreeOneTransportMultiplier lam ρ v z*F z

theorem actualDegreeOneTransportBoundedSourceMass (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0)
    (F:UnitTorus2→ℂ) (C:ℝ) (hC:0≤C) (hF:∀z,‖F z‖≤C):
    Tendsto (fun lam:ℝ=>ENNReal.ofReal lam*(∫⁻ z:UnitTorus2,ENNReal.ofReal (‖actualDegreeOneTransportCorrector lam ρ v F z‖^2)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  have hlim:= ENNReal.Tendsto.const_mul (actualDegreeOneTransportMassLimit ρ hρ v hv) (a:=ENNReal.ofReal (C^2)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun _=>zero_le _)
  · apply Eventually.of_forall
    intro lam
    have hbound:∀z:UnitTorus2,ENNReal.ofReal (‖actualDegreeOneTransportCorrector lam ρ v F z‖^2)≤
        ENNReal.ofReal (C^2)*ENNReal.ofReal (actualDegreeOneTransportKernel lam ρ v z):=by
      intro z
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      unfold actualDegreeOneTransportCorrector
      rw [norm_mul,mul_pow,actualDegreeOneTransportMultiplierNorm]
      rw [mul_comm (C^2)]
      apply mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hF z))
      rw [←actualDegreeOneTransportMultiplierNorm];positivity
    apply (mul_le_mul_left' (lintegral_mono hbound) _).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ac_rfl

theorem actualDegreeOneTransportBoundedSourceStrong (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0)
    (F:UnitTorus2→ℂ) (C:ℝ) (hC:0≤C) (hF:∀z,‖F z‖≤C):
    Tendsto (fun lam:ℝ=>∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportCorrector lam ρ v F z-actualDegreeOneTransportCorrector 0 ρ v F z‖^2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  have hlim:= ENNReal.Tendsto.const_mul (actualDegreeOneTransportStrongWeightedEnergy ρ hρ v hv) (a:=ENNReal.ofReal (C^2)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun _=>zero_le _)
  · apply Eventually.of_forall
    intro lam
    have hbound:∀z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
        ‖actualDegreeOneTransportCorrector lam ρ v F z-actualDegreeOneTransportCorrector 0 ρ v F z‖^2)≤
      ENNReal.ofReal (C^2)*ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
        ‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2):=by
      intro z
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      unfold actualDegreeOneTransportCorrector
      rw [←sub_mul,norm_mul,mul_pow]
      rw [mul_comm (C^2),←mul_assoc]
      apply mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hF z))
      have he:0≤scalarTorusSymbol z:=(mul_nonneg (by positivity) (sq_nonneg _)).trans (actualScalarSymbolRadiusBounds z).1
      unfold actualTransportLogWeight
      positivity
    apply (lintegral_mono hbound).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

#print axioms actualDegreeOneTransportBoundedSourceMass
#print axioms actualDegreeOneTransportBoundedSourceStrong
end
end ASEPTwoPin
