import LuRowlettActualNearLimit
import LuRowlettActualFarKernel
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

instance : positiveRadiusFilter.IsCountablyGenerated := by unfold positiveRadiusFilter; infer_instance

theorem positiveRadiusTendsto : Tendsto (fun r:{r:ℝ // 0<r}=>r.val) positiveRadiusFilter (𝓝 0) := by
  unfold positiveRadiusFilter
  exact tendsto_comap.mono_right nhdsWithin_le_nhds

theorem farMajorantTendsto (ζ:ℂ) :
    Tendsto (fun r:{r:ℝ // 0<r}=>farMajorant r.1 ζ) positiveRadiusFilter (𝓝 0) := by
  by_cases hζ:ζ=0
  · subst ζ; have he: (fun r:{r:ℝ // 0<r}=>farMajorant r.1 (0:ℂ)) = fun _=>0 := by
      funext r; unfold farMajorant; simp [show ¬4*r.val<0 by linarith [r.property]]
    rw [he]; exact tendsto_const_nhds
  have hn:0<‖ζ‖:=norm_pos_iff.mpr hζ
  have hlim:Tendsto (fun r:{r:ℝ // 0<r}=>4*r.val/‖ζ‖) positiveRadiusFilter (𝓝 0):=by
    simpa using (tendsto_const_nhds.mul positiveRadiusTendsto).div_const ‖ζ‖
  apply hlim.congr'
  have he:∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,r.val<‖ζ‖/4:=
    positiveRadiusTendsto.eventually_lt_const (by positivity)
  filter_upwards [he] with r hr
  unfold farMajorant
  exact (if_pos (by linarith) : farMajorant r.val ζ=4*r.val/‖ζ‖).symm

theorem farMajorantIntegralTendsto (μ:Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ ζ,farMajorant r.1 ζ ∂μ) positiveRadiusFilter (𝓝 0) := by
  have h:=tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun r:{r:ℝ // 0<r}=>farMajorant r.1) (f:=fun _=>0) (fun _=>1)
    (Eventually.of_forall (fun r=>(farMajorantMeasurable r.1).aestronglyMeasurable))
    (Eventually.of_forall (fun r=>Eventually.of_forall (fun ζ=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (farMajorantBound r.1 r.2 ζ).1]
      exact (farMajorantBound r.1 r.2 ζ).2)))
    (integrable_const 1)
    (Eventually.of_forall farMajorantTendsto)
  simpa using h

def signedFarPotential (μ:SignedMeasure ℂ) (r:ℝ) (w:ℂ) :=
  (∫ ζ,farKernel r w ζ ∂μ.toJordanDecomposition.posPart) -
  (∫ ζ,farKernel r w ζ ∂μ.toJordanDecomposition.negPart)

def farUniformBound (μ:SignedMeasure ℂ) (r:ℝ) :=
  (∫ ζ,farMajorant r ζ ∂μ.toJordanDecomposition.posPart) +
  (∫ ζ,farMajorant r ζ ∂μ.toJordanDecomposition.negPart)

theorem farUniformBoundTendsto (μ:SignedMeasure ℂ) :
    Tendsto (fun r:{r:ℝ // 0<r}=>farUniformBound μ r.1) positiveRadiusFilter (𝓝 0):=by
  simpa [farUniformBound] using (farMajorantIntegralTendsto μ.toJordanDecomposition.posPart).add
    (farMajorantIntegralTendsto μ.toJordanDecomposition.negPart)

theorem farIntegralBound (μ:Measure ℂ) [IsFiniteMeasure μ] (r:ℝ) (hr:0<r) (w:ℂ) (hw:w∈annulus) :
    |∫ ζ,farKernel r w ζ ∂μ|≤∫ ζ,farMajorant r ζ ∂μ := by
  have hmaj:Integrable (farMajorant r) μ:=(integrable_const 1).mono' (farMajorantMeasurable r).aestronglyMeasurable
    (Eventually.of_forall (fun ζ=>by rw [Real.norm_eq_abs,abs_of_nonneg (farMajorantBound r hr ζ).1]; exact (farMajorantBound r hr ζ).2))
  have hk:Integrable (farKernel r w) μ:=hmaj.mono' (farKernelMeasurable r w).aestronglyMeasurable
    (Eventually.of_forall (fun ζ=>by rw [Real.norm_eq_abs]; exact farKernelBound r hr w ζ hw))
  exact (abs_integral_le_integral_abs).trans (integral_mono hk.abs hmaj (fun ζ=>farKernelBound r hr w ζ hw))

theorem signedFarUniformBound (μ:SignedMeasure ℂ) (r:ℝ) (hr:0<r) (w:ℂ) (hw:w∈annulus) :
    |signedFarPotential μ r w|≤farUniformBound μ r := by
  unfold signedFarPotential farUniformBound
  exact (abs_sub _ _).trans (add_le_add (farIntegralBound _ r hr w hw) (farIntegralBound _ r hr w hw))

#print axioms farUniformBoundTendsto
#print axioms signedFarUniformBound
end
end LuRowlettLogPotential
