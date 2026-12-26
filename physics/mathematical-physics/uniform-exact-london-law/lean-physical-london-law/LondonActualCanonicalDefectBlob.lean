import LondonActualGroupedUniformLower
import LondonActualNormalizedSmoothRadialNewton
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Actual compact normalized radial smooth charge, with all integrals
and derivative bounds constructed, not an assumption of the London
law. Its strict half-ball support ensures the gradient vanishes well
before the support radius of the field argument. -/
theorem actual_london_canonical_defect_blob:Nonempty (LondonRadialNormalizedBlob μ) :=by
  let F:=fun z:E=>Real.smoothTransition (1-4*‖z‖^2)
  have hF:ContDiff ℝ 1 F:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hF0(z:E):0≤F z:=Real.smoothTransition.nonneg _
  have hFS(z:E)(hz:1/2≤‖z‖):F z=0:=
    Real.smoothTransition.zero_of_nonpos (by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) hz 2])
  obtain ⟨hFI,_,_,_⟩:=london_cont_unit_support_properties μ F hF.continuous (fun z hz=>hFS z (by linarith))
  let m:=∫z:E,F z ∂μ
  have hm:0<m:=by
    apply integral_pos_of_integrable_nonneg_nonzero hF.continuous hFI hF0 (x:=0)
    simp [F,Real.smoothTransition.one_of_one_le]
  let ζ:=fun z:E=>m⁻¹*F z
  have hζ:ContDiff ℝ 1 ζ:=contDiff_const.mul hF
  have hζS(z:E)(hz:1/2≤‖z‖):ζ z=0:=by simp [ζ,hFS z hz]
  let G:=londonAtomicGradient ζ
  have hG:=london_atomic_gradient_actual ζ hζ
  have hGS(z:E)(hz:1≤‖z‖):G z=0:=by
    have hN:{w:E | (1/2:ℝ)<‖w‖}∈𝓝 z:=(isOpen_lt continuous_const continuous_norm).mem_nhds (show (1/2:ℝ)<‖z‖ from (by norm_num : (1/2:ℝ)<1).trans_le hz)
    have hEq:ζ=ᶠ[𝓝 z] fun _=>0:=by filter_upwards [hN] with w hw;exact hζS w hw.le
    have hD:HasFDerivAt ζ (0:E→L[ℝ]ℝ) z:=(hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq hEq
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_zero]
    exact (hG.2 z).unique hD
  have hζS1(z:E)(hz:1≤‖z‖):ζ z=0:=hζS z (by linarith)
  obtain ⟨hζI,B,hB,hBB⟩:=london_cont_unit_support_properties μ ζ hζ.continuous hζS1
  obtain ⟨hGI,C,hC,hCC⟩:=london_cont_unit_support_properties μ G hG.1 hGS
  refine ⟨⟨ζ,G,hζ.continuous,hG.1,hG.2,hζI,hGI,?_,?_,B,C,hB,hC,hBB,hCC,hζS1,hGS,?_⟩⟩
  · unfold ζ;rw [integral_const_mul];exact inv_mul_cancel₀ hm.ne'
  · intro x;exact mul_nonneg (inv_nonneg.mpr hm.le) (hF0 x)
  · intro x y h;simp [ζ,F,h]
#print axioms actual_london_canonical_defect_blob
end
end LondonLower
