import LondonActualOddEnergyCarrier
import Mathlib.Analysis.InnerProductSpace.Completion
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

abbrev LondonActualEnergyHilbert (μ:Measure E) [IsAddHaarMeasure μ] (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):=
  UniformSpace.Completion (LondonEnergyCarrier μ hDim b)

def londonEnergyCompletionEmbed:LondonEnergyCarrier μ hDim b→ₗᵢ[ℝ] LondonActualEnergyHilbert μ hDim b:=Completion.toComplₗᵢ (𝕜:=ℝ) (E:=LondonEnergyCarrier μ hDim b)

def londonEnergyL2Embedding:LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=
  let j:LondonEnergyCarrier μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonCoreL2Continuous (μ:=μ) (hDim:=hDim) (b:=b)
  let e:LondonEnergyCarrier μ hDim b→L[ℝ] LondonActualEnergyHilbert μ hDim b:=Completion.toComplL
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hIso:IsUniformInducing e:=(Completion.toComplₗᵢ (𝕜:=ℝ) (E:=LondonEnergyCarrier μ hDim b)).isometry.isUniformInducing
  j.extend e hDense hIso

lemma london_energy_l2_embedding_core (f:LondonEnergyCarrier μ hDim b):
    londonEnergyL2Embedding (londonEnergyCompletionEmbed f)=londonCoreL2Continuous f:=by
  let e:LondonEnergyCarrier μ hDim b→L[ℝ] LondonActualEnergyHilbert μ hDim b:=Completion.toComplL
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hIso:IsUniformInducing e:=(Completion.toComplₗᵢ (𝕜:=ℝ) (E:=LondonEnergyCarrier μ hDim b)).isometry.isUniformInducing
  exact ContinuousLinearMap.extend_eq (londonCoreL2Continuous (μ:=μ) (hDim:=hDim) (b:=b)) e hDense hIso f

def londonActualCompactEnergyEmbed (ψ:LondonCompactOddPair E):LondonActualEnergyHilbert μ hDim b:=
  londonEnergyCompletionEmbed (μ:=μ) (hDim:=hDim) (b:=b) ⟨london_compact_pair_to_core ψ⟩

/-- Actual complete energy Hilbert space realized by norm completing
the literal compact odd/odd physical Coulomb form. The compact
core embeds densely by construction; actual L² readout extends
continuously using the now-proved odd gap. No hypothesized Hilbert
space/core/embedding remains in the upper variational formalization. -/
theorem actual_london_energy_hilbert_realization:
    DenseRange (londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b)) ∧
    (∀ψ:LondonCompactOddPair E,‖londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b) ψ‖^2=londonPairAtomicForm μ b ψ.wave) ∧
    (∀ψ:LondonCompactOddPair E,londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b) (londonActualCompactEnergyEmbed ψ)=londonCorePairLp μ hDim b ψ):=by
  refine ⟨?_,?_,?_⟩
  · have hDense:DenseRange (fun f:LondonEnergyCarrier μ hDim b=>(f:LondonActualEnergyHilbert μ hDim b)):=Completion.denseRange_coe
    apply hDense.mono
    intro H hH
    obtain ⟨f,rfl⟩:=hH
    refine ⟨london_core_to_compact_pair f.core,?_⟩
    unfold londonActualCompactEnergyEmbed
    have H:(⟨london_compact_pair_to_core (london_core_to_compact_pair f.core)⟩:LondonEnergyCarrier μ hDim b)=f:=by
      cases f;congr 1
    rw [H];rfl
  · intro ψ
    unfold londonActualCompactEnergyEmbed londonEnergyCompletionEmbed
    rw [Completion.toComplₗᵢ.norm_map,london_core_norm_sq,london_core_bilinear_diag]
    rfl
  · intro ψ
    unfold londonActualCompactEnergyEmbed
    rw [london_energy_l2_embedding_core]
    apply Lp.ext
    change ((londonCoreL2Continuous (⟨london_compact_pair_to_core (μ:=μ) (hDim:=hDim) (b:=b) ψ⟩:LondonEnergyCarrier μ hDim b)):E×E→ℝ)=ᶠ[ae (μ.prod μ)] (londonCorePairLp μ hDim b ψ)
    unfold londonCoreL2Continuous londonCoreL2Linear londonCoreL2 londonCorePairLp
    filter_upwards [(london_core_mass_memLp (london_compact_pair_to_core (μ:=μ) (hDim:=hDim) (b:=b) ψ)).coeFn_toLp,
      (actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b).1.coeFn_toLp] with p hp hq
    exact hp.trans hq.symm

#print axioms actual_london_energy_hilbert_realization
end
end LondonLower
