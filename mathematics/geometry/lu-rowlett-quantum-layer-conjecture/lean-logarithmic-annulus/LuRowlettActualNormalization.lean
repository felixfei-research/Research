import LuRowlettActualMetricLp
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def normalizationKernel (r:ℝ) (ζ:ℂ) := Real.log (max r ‖ζ‖)
def logPotential (μ:SignedMeasure ℂ) (z:ℂ) :=
  (∫ ζ,Real.log ‖z-ζ‖ ∂μ.toJordanDecomposition.posPart) -
  (∫ ζ,Real.log ‖z-ζ‖ ∂μ.toJordanDecomposition.negPart)
def normalizationConstant (μ:SignedMeasure ℂ) (h:ℂ→ℝ) (r:ℝ) :=
  h 0+(∫ ζ,normalizationKernel r ζ ∂μ.toJordanDecomposition.posPart)-
    (∫ ζ,normalizationKernel r ζ ∂μ.toJordanDecomposition.negPart)
def conformalLogFactor (μ:SignedMeasure ℂ) (h:ℂ→ℝ) (γ:ℝ) (z:ℂ) :=
  γ*Real.log ‖z‖+h z+logPotential μ z

def scaleFactor (μ:SignedMeasure ℂ) (h:ℂ→ℝ) (γ r:ℝ) :=
  r^(γ+1)*Real.exp (normalizationConstant μ h r)

theorem normalizationIntegrable (μ:Measure ℂ) [IsFiniteMeasure μ] (R:ℝ)
    (hμ:∀ᵐ ζ∂μ,‖ζ‖≤R) (r:ℝ) (hr:0<r) :
    Integrable (normalizationKernel r) μ := by
  apply (integrable_const (|Real.log r|+|Real.log (max r R)|)).mono'
    (show Measurable (normalizationKernel r) from by unfold normalizationKernel; fun_prop).aestronglyMeasurable
  filter_upwards [hμ] with ζ hζ
  rw [Real.norm_eq_abs]
  unfold normalizationKernel
  have hlo:Real.log r≤Real.log (max r ‖ζ‖):=Real.log_le_log hr (le_max_left _ _)
  have hhi:Real.log (max r ‖ζ‖)≤Real.log (max r R):=
    Real.log_le_log (hr.trans_le (le_max_left _ _)) (max_le_max le_rfl hζ)
  rw [abs_le]; constructor <;> linarith [le_abs_self (Real.log r),neg_abs_le (Real.log r),le_abs_self (Real.log (max r R)),abs_nonneg (Real.log r),abs_nonneg (Real.log (max r R))]

theorem normalizedKernelIntegrableAE (μ:Measure ℂ) [IsFiniteMeasure μ] (r:ℝ) (hr:0<r) :
    ∀ᵐ w∂annulusMeasure,Integrable (normalizedLogKernel r w) μ := by
  filter_upwards [ae_restrict_mem annulusMeasurable, normalizedLogKernelSplitAE r hr μ,
    (nearKernelProdIntegrable (nearMap r μ) (nearMapSupport r hr μ)).prod_right_ae] with w hw hsplit hnear
  have hmap:Integrable (nearKernel w ∘ scaleNear r) (μ.restrict (nearBall r)):=
    (integrable_map_measure (nearKernelSectionMeasurable w).aestronglyMeasurable (scaleNearMeasurable r).aemeasurable).mp hnear
  have hnearI:Integrable ((nearBall r).indicator (nearKernel w ∘ scaleNear r)) μ :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2 hmap
  have hfarI:=farKernelSectionIntegrable μ r hr w hw
  apply (hnearI.add hfarI).congr
  filter_upwards [hsplit] with ζ hζ
  rw [hζ]
  simp [Set.indicator,nearBall,mem_closedBall,dist_eq_norm,Pi.add_apply]

theorem normalizedPotentialFormulaAE (μ:Measure ℂ) [IsFiniteMeasure μ] (R:ℝ)
    (hμ:∀ᵐ ζ∂μ,‖ζ‖≤R) (r:ℝ) (hr:0<r) :
    ∀ᵐ w∂annulusMeasure,
      (∫ ζ, normalizedLogKernel r w ζ ∂μ) =
      (∫ ζ,Real.log ‖(r:ℂ)*w-ζ‖ ∂μ) - ∫ ζ,normalizationKernel r ζ ∂μ := by
  have hi:=normalizationIntegrable μ R hμ r hr
  filter_upwards [normalizedKernelIntegrableAE μ r hr] with w hw
  have hf:Integrable (fun ζ=>Real.log ‖(r:ℂ)*w-ζ‖) μ:=by
    apply (hw.add hi).congr
    exact Eventually.of_forall (fun ζ=>by unfold normalizedLogKernel normalizationKernel; simp)
  exact integral_sub hf hi

theorem actualOriginalErrorAE (μ:SignedMeasure ℂ) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R) (h:ℂ→ℝ) (γ r:ℝ) (hr:0<r) :
    ∀ᵐ w∂annulusMeasure,
      actualNormalizedError μ h r w =
        conformalLogFactor μ h γ ((r:ℂ)*w)-γ*Real.log r-γ*Real.log ‖w‖-
          normalizationConstant μ h r := by
  filter_upwards [ae_restrict_mem annulusMeasurable,
    normalizedPotentialFormulaAE μ.toJordanDecomposition.posPart R (ae_mono (positivePart_le_variation μ) hμ) r hr,
    normalizedPotentialFormulaAE μ.toJordanDecomposition.negPart R (ae_mono (negativePart_le_variation μ) hμ) r hr] with w hw hpos hneg
  unfold actualNormalizedError normalizedSignedPotential conformalLogFactor logPotential normalizationConstant smoothError
  rw [hpos,hneg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Real.log_mul hr.ne' (ne_of_gt (by linarith [hw.1]))]
  ring

theorem actualOriginalMetricAE (μ:SignedMeasure ℂ) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R) (h:ℂ→ℝ) (γ r:ℝ) (hr:0<r) :
    ∀ᵐ w∂annulusMeasure,
      actualNormalizedMetric μ h γ r w =
        r^2*Real.exp (2*conformalLogFactor μ h γ ((r:ℂ)*w))/(scaleFactor μ h γ r)^2 := by
  filter_upwards [ae_restrict_mem annulusMeasurable,actualOriginalErrorAE μ R hμ h γ r hr] with w hw he
  have hn:0<‖w‖:=by linarith [hw.1]
  unfold actualNormalizedMetric scaleFactor
  rw [he,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos hr]
  rw [show r^2=Real.exp (2*Real.log r) by rw [mul_comm,Real.exp_mul,Real.exp_log hr,Real.rpow_two]]
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,pow_two,←Real.exp_add,←Real.exp_sub]
  congr 1
  ring

#print axioms actualOriginalErrorAE
#print axioms actualOriginalMetricAE
end
end LuRowlettLogPotential
