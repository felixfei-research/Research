import LondonActualDependentDipoleTrace
import LondonActualC6UniformNearOptimizer
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

/-- The actual canonical completed-form coefficient is independent of
the unit separation orientation, as equality of the true variational
suprema rather than an assumed isotropic scalar. -/
theorem actual_london_canonical_C6_orientation (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis J ℝ E)
    (e v:E)(he:‖e‖=1)(hv:‖v‖=1):
    londonActualCanonicalC6 μ hDim b e he=londonActualCanonicalC6 μ hDim b v hv:=by
  let Jmap:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
  let emb:=londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b)
  obtain ⟨hDense,hForm,hEmbed⟩:=actual_london_energy_hilbert_realization (μ:=μ) (hDim:=hDim) (b:=b)
  have hLe(e v:E)(he:‖e‖=1)(hv:‖v‖=1):
      londonActualCanonicalC6 μ hDim b v hv≤londonActualCanonicalC6 μ hDim b e he:=by
    have H:=actual_london_c6_uniform_compact_odd_trials μ hDim b e he Jmap emb hDense hForm hEmbed
    have N:=actual_london_c6_compact_core_near_optimizer μ hDim b v hv Jmap emb hDense hForm hEmbed
    by_contra Hn
    have h:=lt_of_not_ge Hn
    let ε:ℝ:=(londonActualCanonicalC6 μ hDim b v hv-londonActualCanonicalC6 μ hDim b e he)/2
    have hε:0<ε:=by unfold ε;linarith
    obtain ⟨ψ,hψ⟩:=N.2 ε hε
    have hUp:=H.1 v hv ψ
    change londonActualCanonicalC6 μ hDim b v hv-ε≤_ at hψ
    change _≤londonActualCanonicalC6 μ hDim b e he at hUp
    unfold ε at hψ
    linarith only [h,hψ,hUp]
  exact le_antisymm (hLe v e hv he) (hLe e v he hv)

#print axioms actual_london_canonical_C6_orientation
end
end LondonLower
