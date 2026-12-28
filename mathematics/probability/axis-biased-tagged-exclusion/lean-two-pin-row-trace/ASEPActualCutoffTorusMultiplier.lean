import ASEPActualVacancyHighInputLowSummability
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualCutoffTorusSymbol (χ1 χ2:ℝ→ℝ) (γ c C R:ℝ) (n:ℕ) (z:UnitTorus2):ℝ:=
  if n=0 then 1 else
    if physicalMomentumRadius z=0 then 0 else
      actualDoubleLogCutoff χ1 χ2 γ (Real.log (C/physicalMomentumRadius z)/c) R n

theorem actualCutoffTorusSymbol_measurable (χ1 χ2:ℝ→ℝ) (h1:Measurable χ1) (h2:Measurable χ2)
    (γ c C R:ℝ) (n:ℕ):Measurable (actualCutoffTorusSymbol χ1 χ2 γ c C R n):=by
  unfold actualCutoffTorusSymbol
  split_ifs with h
  · exact measurable_const
  · apply Measurable.ite ((measurableSet_singleton 0).preimage physicalMomentumRadius_continuous.measurable) measurable_const
    unfold actualDoubleLogCutoff actualCutoffFirstArgument actualCutoffSecondArgument actualCutoffDegreeScale
    have hb:Measurable (fun z:UnitTorus2=>max (((n:ℝ)+1)^γ) (Real.log (C/physicalMomentumRadius z)/c)):=
      measurable_const.max ((measurable_const.div physicalMomentumRadius_continuous.measurable).log.div measurable_const)
    have ha:Measurable (fun z:UnitTorus2=>Real.log (1+(n:ℝ)/max (((n:ℝ)+1)^γ) (Real.log (C/physicalMomentumRadius z)/c))/R):=
      (measurable_const.add (measurable_const.div hb)).log.div measurable_const
    have hd:Measurable (fun z:UnitTorus2=>Real.log (1+max (((n:ℝ)+1)^γ) (Real.log (C/physicalMomentumRadius z)/c))/R):=
      (measurable_const.add hb).log.div measurable_const
    exact (h1.comp ha).mul (h2.comp hd)

theorem actualCutoffTorusSymbol_bound (χ1 χ2:ℝ→ℝ) (h1:∀x,0≤χ1 x∧χ1 x≤1) (h2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (n:ℕ) (z:UnitTorus2):0≤actualCutoffTorusSymbol χ1 χ2 γ c C R n z ∧
     actualCutoffTorusSymbol χ1 χ2 γ c C R n z≤1:=by
  unfold actualCutoffTorusSymbol
  split_ifs
  · norm_num
  · norm_num
  · unfold actualDoubleLogCutoff
    exact ⟨mul_nonneg (h1 _).1 (h2 _).1,mul_le_one₀ (h1 _).2 (h2 _).1 (h2 _).2⟩

theorem actualCutoffTorusSymbol_tendsto (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hχ1:χ1 0=1) (hχ2:χ2 0=1) (γ c C:ℝ) (n:ℕ) (z:UnitTorus2) (hz:physicalMomentumRadius z≠0):
    Tendsto (fun i:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n z) atTop (𝓝 1):=by
  unfold actualCutoffTorusSymbol
  by_cases h:n=0
  · simp [h]
  · simp only [h,if_false,hz]
    unfold actualDoubleLogCutoff
    let a:=actualCutoffFirstArgument γ (Real.log (C/physicalMomentumRadius z)/c) n
    let b:=actualCutoffSecondArgument γ (Real.log (C/physicalMomentumRadius z)/c) n
    have ht:Tendsto (fun i:ℕ=>(i:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hA:Tendsto (fun i:ℕ=>χ1 (a/(i:ℝ))) atTop (𝓝 1):=by
      have ha:Tendsto (fun i:ℕ=>a/(i:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using ht.const_mul a
      rw [←hχ1]
      exact h1.tendsto.comp ha
    have hB:Tendsto (fun i:ℕ=>χ2 (b/(i:ℝ))) atTop (𝓝 1):=by
      have hb:Tendsto (fun i:ℕ=>b/(i:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using ht.const_mul b
      rw [←hχ2]
      exact h2.tendsto.comp hb
    simpa using hA.mul hB

theorem actualCutoffTorusSymbol_tendsto_ae (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hχ1:χ1 0=1) (hχ2:χ2 0=1) (γ c C:ℝ) (n:ℕ):
    ∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n z) atTop (𝓝 1):=by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (actualTorusRadialBoundaryNull 0)] with z hz
  exact actualCutoffTorusSymbol_tendsto χ1 χ2 h1 h2 hχ1 hχ2 γ c C n z hz

#print axioms actualCutoffTorusSymbol_measurable
#print axioms actualCutoffTorusSymbol_bound
#print axioms actualCutoffTorusSymbol_tendsto_ae
end
end ASEPTwoPin
