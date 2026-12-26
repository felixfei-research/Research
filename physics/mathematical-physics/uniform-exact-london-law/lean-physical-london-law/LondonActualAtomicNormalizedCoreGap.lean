import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma actual_london_normalized_core_full_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀(f:E→ℝ),ContDiff ℝ 1 f→∀T:ℝ,0<T→(∀x:E,T≤‖x‖→f x=0)→
      γ*((∫x:E,(f x)^2 ∂μ)-(∫x:E,londonHydrogenOrbital μ x*f x ∂μ)^2)≤londonAtomicForm μ b f:=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_hydrogen_full_positive_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro f hf T hT hSupp
  have H:=hGap f hf T hT hSupp
  have hM:=actual_london_hydrogen_mass_pos μ hDim
  have he:(∫x:E,londonHydrogenOrbital μ x*f x ∂μ)=(∫x:E,f x*londonHydrogenRaw x ∂μ)/Real.sqrt (londonHydrogenMass μ):=by
    unfold londonHydrogenOrbital
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [he,div_pow,Real.sq_sqrt hM.le]
  exact H

#print axioms actual_london_normalized_core_full_gap
end
end LondonLower
