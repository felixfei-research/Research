import LondonActualOddEnergyHilbert
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- The actual 3/4 compact-core gap extends to the entire completed
energy Hilbert space by dense continuity. -/
theorem actual_london_energy_hilbert_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∀v:LondonActualEnergyHilbert μ hDim b,
      ‖londonEnergyL2Embedding v‖^2≤(4/3:ℝ)*‖v‖^2:=by
  let j:LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonEnergyL2Embedding
  let e:LondonEnergyCarrier μ hDim b→ₗᵢ[ℝ] LondonActualEnergyHilbert μ hDim b:=londonEnergyCompletionEmbed
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hClosed:IsClosed {v:LondonActualEnergyHilbert μ hDim b|‖j v‖^2≤(4/3:ℝ)*‖v‖^2}:=
    isClosed_le (j.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  intro v
  change ‖j v‖^2≤(4/3:ℝ)*‖v‖^2
  refine hDense.induction_on v hClosed (fun f=>?_)
  rw [show j (e f)=londonCoreL2 f from london_energy_l2_embedding_core f, e.norm_map,london_core_l2_norm_sq,london_core_norm_sq]
  linarith only [london_core_bilinear_coercive f.core]

def londonActualCanonicalC6 (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1):ℝ:=
  londonC6FormCoefficient μ hDim e he (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b))

def londonActualCanonicalInverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1):LondonActualEnergyHilbert μ hDim b:=
  londonC6WeakInverse μ hDim e he (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b))

/-- Canonical physical odd/odd completed-form inverse, positivity and
explicit bound, with its exact weak variational equation against every
actual compact odd/odd test. No dense core, gap, source closure, or
continuous L² readout is hypothesized. -/
theorem actual_london_canonical_c6_weak_inverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1):
    let C6:=londonActualCanonicalC6 μ hDim b e he
    let u:=londonActualCanonicalInverse μ hDim b e he
    0<C6 ∧ C6≤192 ∧ C6=‖u‖^2 ∧
    ∀ψ:LondonCompactOddPair E,
      ⟪u,londonActualCompactEnergyEmbed ψ⟫_ℝ=∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ:=by
  intro C6 u
  let j:LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonEnergyL2Embedding
  let emb:LondonCompactOddPair E→LondonActualEnergyHilbert μ hDim b:=londonActualCompactEnergyEmbed
  obtain ⟨hDense,hForm,hEmbed⟩:=actual_london_energy_hilbert_realization (μ:=μ) (hDim:=hDim) (b:=b)
  obtain ⟨hPos,hBound⟩:=actual_london_c6_coefficient_positive_from_core μ hDim b e he j emb (actual_london_energy_hilbert_gap μ hDim b) hEmbed
  obtain ⟨hU,hCoeff⟩:=actual_london_c6_weak_inverse μ hDim e he j
  refine ⟨hPos,hBound,hCoeff,?_⟩
  intro ψ
  change ⟪u,emb ψ⟫_ℝ=_
  rw [show ⟪u,emb ψ⟫_ℝ=⟪londonC6SourceLp μ hDim e he,j (emb ψ)⟫_ℝ from hU _,hEmbed,london_l2_source_core_inner]

#print axioms actual_london_energy_hilbert_gap
#print axioms actual_london_canonical_c6_weak_inverse
end
end LondonLower
