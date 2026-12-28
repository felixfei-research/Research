import LuRowlettActualLogSplit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def normalizedSignedPotential (μ:SignedMeasure ℂ) (r:ℝ) (w:ℂ) :=
  (∫ ζ,normalizedLogKernel r w ζ ∂μ.toJordanDecomposition.posPart)-
  (∫ ζ,normalizedLogKernel r w ζ ∂μ.toJordanDecomposition.negPart)

theorem nearKernelSectionMeasurable (w:ℂ) : Measurable (nearKernel w) := by
  unfold nearKernel; fun_prop

theorem farKernelJointMeasurable (r:ℝ) : Measurable (fun p : ℂ × ℂ => farKernel r p.1 p.2) := by
  unfold farKernel
  exact Measurable.ite (measurableSet_lt measurable_const (continuous_norm.comp continuous_snd).measurable) (by fun_prop) measurable_const

theorem farKernelSectionIntegrable (μ:Measure ℂ) [IsFiniteMeasure μ] (r:ℝ) (hr:0<r) (w:ℂ) (hw:w∈annulus) :
    Integrable (farKernel r w) μ := by
  apply (integrable_const 1).mono' (farKernelMeasurable r w).aestronglyMeasurable
  exact Eventually.of_forall (fun ζ=>by rw [Real.norm_eq_abs]; exact (farKernelBound r hr w ζ hw).trans (farMajorantBound r hr ζ).2)

theorem positivePotentialSplitAE (μ:Measure ℂ) [IsFiniteMeasure μ] (r:ℝ) (hr:0<r) :
    ∀ᵐ w∂annulusMeasure,
      (∫ ζ,normalizedLogKernel r w ζ ∂μ) =
      kernelPotential (nearMap r μ) w + ∫ ζ,farKernel r w ζ ∂μ := by
  filter_upwards [ae_restrict_mem annulusMeasurable, normalizedLogKernelSplitAE r hr μ,
    (nearKernelProdIntegrable (nearMap r μ) (nearMapSupport r hr μ)).prod_right_ae] with w hw hsplit hnear
  have hmap:Integrable (nearKernel w ∘ scaleNear r) (μ.restrict (nearBall r)):=by
    exact (integrable_map_measure (nearKernelSectionMeasurable w).aestronglyMeasurable
      (scaleNearMeasurable r).aemeasurable).mp hnear
  have hnearI:Integrable ((nearBall r).indicator (nearKernel w ∘ scaleNear r)) μ :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2 hmap
  have hfarI:=farKernelSectionIntegrable μ r hr w hw
  have heq:normalizedLogKernel r w =ᶠ[ae μ] fun ζ=>(nearBall r).indicator (nearKernel w ∘ scaleNear r) ζ+farKernel r w ζ := by
    filter_upwards [hsplit] with ζ hζ
    rw [hζ]
    simp [Set.indicator,nearBall,mem_closedBall,dist_eq_norm,Function.comp_def]
  rw [integral_congr_ae heq,integral_add hnearI hfarI,integral_indicator (show MeasurableSet (nearBall r) from isClosed_closedBall.measurableSet)]
  unfold kernelPotential nearMap
  rw [integral_map (scaleNearMeasurable r).aemeasurable (nearKernelSectionMeasurable w).aestronglyMeasurable]
  rfl

theorem actualSignedPotentialSplitAE (μ:SignedMeasure ℂ) (r:ℝ) (hr:0<r) :
    normalizedSignedPotential μ r =ᶠ[ae annulusMeasure]
      fun w=>signedKernelPotential (nearSigned r hr μ) w + signedFarPotential μ r w := by
  filter_upwards [positivePotentialSplitAE μ.toJordanDecomposition.posPart r hr,
    positivePotentialSplitAE μ.toJordanDecomposition.negPart r hr] with w hpos hneg
  unfold normalizedSignedPotential signedKernelPotential signedFarPotential nearSigned
  rw [hpos,hneg,JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change (kernelPotential (nearMap r μ.toJordanDecomposition.posPart) w+_)-_ =
    (kernelPotential (nearMap r μ.toJordanDecomposition.posPart) w-kernelPotential (nearMap r μ.toJordanDecomposition.negPart) w)+_
  ring

#print axioms actualSignedPotentialSplitAE
end
end LuRowlettLogPotential
