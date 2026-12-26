import NativeFockR166
noncomputable section
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable (X:Type*)[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable (V:Type*)[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure][μ.Regular]
abbrev JointComplexL2:=Lp ℂ 2 (μ.prod (volume:Measure V))
def physicalPartialRange:Submodule ℂ (JointComplexL2 X V μ):=LinearMap.range (physicalCompactToLp X V μ).toLinearMap
def physicalPartialRangeEquiv:physicalCompactSchwartz X V≃ₗ[ℂ]physicalPartialRange X V μ:=
  LinearEquiv.ofInjective (physicalCompactToLp X V μ).toLinearMap (physical_compact_toLp_injective X V μ)

def physicalPartialCoreMap:physicalPartialRange X V μ→ₗ[ℂ]JointComplexL2 X V μ:=
  (physicalPartialCompactMap μ).comp (physicalPartialRangeEquiv X V μ).symm.toLinearMap

theorem physical_partial_range_symm_read (y:physicalPartialRange X V μ):
    physicalCompactToLp X V μ ((physicalPartialRangeEquiv X V μ).symm y)=(y:JointComplexL2 X V μ):=
  LinearEquiv.ofInjective_symm_apply (physicalCompactToLp X V μ).toLinearMap y

theorem physical_partial_core_norm (y:physicalPartialRange X V μ):
    ‖physicalPartialCoreMap X V μ y‖=‖y‖:=by
  let f:= (physicalPartialRangeEquiv X V μ).symm y
  change ‖physicalPartialCompactMap μ f‖=_
  rw [physical_partial_compact_norm]
  change ‖physicalCompactToLp X V μ ((physicalPartialRangeEquiv X V μ).symm y)‖=_
  rw [physical_partial_range_symm_read]
  rfl

def physicalPartialCore:physicalPartialRange X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ:=
  ⟨physicalPartialCoreMap X V μ,physical_partial_core_norm X V μ⟩

theorem physical_partial_core_apply (f:physicalCompactSchwartz X V):
    physicalPartialCore X V μ (physicalPartialRangeEquiv X V μ f)=physicalPartialCompactMap μ f:=by
  change physicalPartialCompactMap μ ((physicalPartialRangeEquiv X V μ).symm ((physicalPartialRangeEquiv X V μ) f))=_
  rw [LinearEquiv.symm_apply_apply]

theorem physical_partial_range_dense:DenseRange (physicalPartialRange X V μ).subtypeL:=by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y,⟨f,rfl⟩,h⟩:=Metric.mem_closure_iff.mp ((physical_compact_toLp_dense X V μ) x) ε he
  exact ⟨physicalCompactToLp X V μ f,⟨physicalPartialRangeEquiv X V μ f,rfl⟩,h⟩

def physicalPartialLpCLM:JointComplexL2 X V μ→L[ℂ]JointComplexL2 X V μ:=
  (physicalPartialCore X V μ).toContinuousLinearMap.extend (physicalPartialRange X V μ).subtypeL
    (physical_partial_range_dense X V μ) (physicalPartialRange X V μ).subtypeₗᵢ.isometry.isUniformInducing

theorem physical_partial_Lp_CLM_compact (f:physicalCompactSchwartz X V):
    physicalPartialLpCLM X V μ (physicalCompactToLp X V μ f)=physicalPartialCompactMap μ f:=by
  have H:=ContinuousLinearMap.extend_eq (physicalPartialCore X V μ).toContinuousLinearMap
    (physicalPartialRange X V μ).subtypeL (physical_partial_range_dense X V μ)
    (physicalPartialRange X V μ).subtypeₗᵢ.isometry.isUniformInducing (physicalPartialRangeEquiv X V μ f)
  change physicalPartialLpCLM X V μ (physicalCompactToLp X V μ f)=physicalPartialCore X V μ (physicalPartialRangeEquiv X V μ f) at H
  rw [H,physical_partial_core_apply]

theorem physical_partial_Lp_norm (x:JointComplexL2 X V μ):
    ‖physicalPartialLpCLM X V μ x‖=‖x‖:=by
  refine (physical_compact_toLp_dense X V μ).induction_on x ?_ ?_
  · exact isClosed_eq ((physicalPartialLpCLM X V μ).continuous.norm) continuous_norm
  · intro f
    rw [physical_partial_Lp_CLM_compact]
    exact physical_partial_compact_norm μ f

def physicalPartialLpIsometry:JointComplexL2 X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ:=
  ⟨(physicalPartialLpCLM X V μ).toLinearMap,physical_partial_Lp_norm X V μ⟩

theorem physical_partial_Lp_isometry_compact_ae (f:physicalCompactSchwartz X V):
    physicalPartialLpIsometry X V μ (physicalCompactToLp X V μ f)=ᵐ[μ.prod (volume:Measure V)]
      physicalPartialFourier f.1:=by
  change physicalPartialLpCLM X V μ (physicalCompactToLp X V μ f)=ᵐ[μ.prod (volume:Measure V)] _
  rw [physical_partial_Lp_CLM_compact]
  exact physical_compact_partial_ae μ f

end NeutralFrohlichFock
