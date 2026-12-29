import ASEPFiniteRangeCyclePhysicalMaskSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeComplexSectorWeightedFiniteSum {ι:Type*} (S:Finset ι)
    (A:ι→ℂ) (E F w:ι→ℝ) (C:ℝ) (hC:0≤C)
    (hw:∀i∈S,0≤w i) (hE:∀i∈S,0≤E i) (hF:∀i∈S,0≤F i)
    (h:∀i∈S,‖A i‖≤C*Real.sqrt (E i)*Real.sqrt (F i)):
    ‖∑i∈S,(w i:ℂ)*A i‖≤C*Real.sqrt (∑i∈S,w i*E i)*Real.sqrt (∑i∈S,w i*F i):=by
  apply asepFiniteRangeComplexSectorFiniteSum _ _ _ _ _ hC
  · exact fun i hi=>mul_nonneg (hw i hi) (hE i hi)
  · exact fun i hi=>mul_nonneg (hw i hi) (hF i hi)
  · intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi),Real.sqrt_mul (hw i hi),Real.sqrt_mul (hw i hi)]
    calc
      _≤w i*(C*Real.sqrt (E i)*Real.sqrt (F i)):=mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
      _=C*(Real.sqrt (w i)*Real.sqrt (E i))*(Real.sqrt (w i)*Real.sqrt (F i)):=by
        have H:=Real.sq_sqrt (hw i hi)
        calc
          _=C*(Real.sqrt (w i))^2*Real.sqrt (E i)*Real.sqrt (F i):=by rw [H];ring
          _=_:=by ring

theorem asepFiniteRangeInsideCycleMaskEnergyNonneg {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (L:Site→Fin 3) (f:(Site→Bool)→ℂ):0≤asepFiniteRangeInsideCycleMaskEnergy v e ρ L f:=by
  unfold asepFiniteRangeInsideCycleMaskEnergy asepFiniteRangeCyclePhysicalEnergyAt
  exact Finset.sum_nonneg fun t _=>Finset.sum_nonneg fun m _=>mul_nonneg
    (actualPalmBernoulliWeightNonneg ρ hρ hρ1 m) (Finset.sum_nonneg fun i _=>sq_nonneg _)

theorem asepFiniteRangeOutsideCycleMaskEnergyNonneg {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (L:Site→Fin 3) (b:Site) (f:(Site→Bool)→ℂ):0≤asepFiniteRangeOutsideCycleMaskEnergy v e ρ L b f:=by
  unfold asepFiniteRangeOutsideCycleMaskEnergy asepFiniteRangeCyclePhysicalEnergyAt
  exact Finset.sum_nonneg fun m _=>mul_nonneg
    (actualPalmBernoulliWeightNonneg ρ hρ hρ1 m) (Finset.sum_nonneg fun i _=>sq_nonneg _)

#print axioms asepFiniteRangeComplexSectorWeightedFiniteSum
#print axioms asepFiniteRangeInsideCycleMaskEnergyNonneg
#print axioms asepFiniteRangeOutsideCycleMaskEnergyNonneg
end
end ASEPTwoPin
