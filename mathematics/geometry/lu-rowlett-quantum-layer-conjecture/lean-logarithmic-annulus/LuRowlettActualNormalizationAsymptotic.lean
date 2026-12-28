import LuRowlettActualScaleEscapeConditional
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem positiveLogAtBot :
    Tendsto (fun r:{r:ℝ // 0<r}=>Real.log r.val) positiveRadiusFilter atBot := by
  unfold positiveRadiusFilter
  exact Real.tendsto_log_nhdsGT_zero.comp tendsto_comap

theorem normalizationRatioPointLimit (ζ:ℂ) (hζ:ζ≠0) :
    Tendsto (fun r:{r:ℝ // 0<r}=>normalizationKernel r.val ζ/Real.log r.val)
      positiveRadiusFilter (𝓝 0) := by
  have h:= (tendsto_const_nhds (x:=Real.log ‖ζ‖)).div_atBot positiveLogAtBot
  apply h.congr'
  filter_upwards [positiveRadiusTendsto.eventually_lt_const (norm_pos_iff.mpr hζ)] with r hr
  rw [normalizationKernel,max_eq_right hr.le]

theorem normalizationRatioBound (ζ:ℂ) (R:ℝ) (hζ:‖ζ‖≤R) (r:ℝ) (hr:0<r)
    (hl:Real.log r≤ -1) :
    |normalizationKernel r ζ/Real.log r|≤1+|Real.log (max 1 R)| := by
  have hr1:r≤1:=by
    have hlog:Real.log r≤Real.log 1:=by simp; linarith
    exact (Real.log_le_log_iff hr one_pos).1 hlog
  have hlo:Real.log r≤normalizationKernel r ζ:=Real.log_le_log hr (le_max_left _ _)
  have hhi:normalizationKernel r ζ≤Real.log (max 1 R):=
    Real.log_le_log (hr.trans_le (le_max_left _ _)) (max_le_max hr1 hζ)
  have hn:-Real.log r≥1:=by linarith
  rw [abs_div,abs_of_nonpos (show Real.log r≤0 by linarith)]
  apply (div_le_iff₀ (show 0< -Real.log r by linarith)).2
  have habs:|normalizationKernel r ζ|≤ -Real.log r+|Real.log (max 1 R)|:=by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log (max 1 R)),le_abs_self (Real.log (max 1 R))]
  exact habs.trans (by nlinarith [mul_nonneg (show 0≤ -Real.log r-1 by linarith) (abs_nonneg (Real.log (max 1 R)))])

theorem normalizationIntegralRatioLimit (μ:Measure ℂ) [IsFiniteMeasure μ] (h0:μ {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ,‖ζ‖≤R) :
    Tendsto (fun r:{r:ℝ // 0<r} => (∫ ζ,normalizationKernel r.val ζ ∂μ)/Real.log r.val)
      positiveRadiusFilter (𝓝 0) := by
  have hne:∀ᵐ ζ∂μ,ζ≠0:=by rw [ae_iff]; simpa using h0
  have hlim:=tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun (r:{r:ℝ // 0<r}) (ζ:ℂ)=>normalizationKernel r.val ζ/Real.log r.val)
    (f:=fun (_:ℂ)=>(0:ℝ)) (fun _=>1+|Real.log (max 1 R)|)
    (Eventually.of_forall (fun r=>(show Measurable (fun ζ=>normalizationKernel r.val ζ/Real.log r.val) from by unfold normalizationKernel; fun_prop).aestronglyMeasurable))
    ((Filter.tendsto_atBot.mp positiveLogAtBot (-1)).mono (fun r hr=>hμ.mono (fun ζ hζ=>by
      rw [Real.norm_eq_abs]; exact normalizationRatioBound ζ R hζ r.val r.property hr)))
    (integrable_const _)
    (hne.mono (fun ζ hζ=>normalizationRatioPointLimit ζ hζ))
  simpa [integral_div] using hlim

theorem normalizationConstantRatioLimit (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R) (h:ℂ→ℝ) :
    Tendsto (fun r:{r:ℝ // 0<r}=>normalizationConstant μ h r.val/Real.log r.val)
      positiveRadiusFilter (𝓝 0) := by
  have hp0:μ.toJordanDecomposition.posPart {0}=0:=le_antisymm ((positivePart_le_variation μ) _ |>.trans_eq h0) (zero_le _)
  have hn0:μ.toJordanDecomposition.negPart {0}=0:=le_antisymm ((negativePart_le_variation μ) _ |>.trans_eq h0) (zero_le _)
  have hp:=normalizationIntegralRatioLimit μ.toJordanDecomposition.posPart hp0 R (ae_mono (positivePart_le_variation μ) hμ)
  have hn:=normalizationIntegralRatioLimit μ.toJordanDecomposition.negPart hn0 R (ae_mono (negativePart_le_variation μ) hμ)
  have hc: Tendsto (fun r:{r:ℝ // 0<r}=>h 0/Real.log r.val) positiveRadiusFilter (𝓝 0):=
    tendsto_const_nhds.div_atBot positiveLogAtBot
  simpa [normalizationConstant,add_div,sub_div] using (hc.add hp).sub hn

/-- The noncritical conformal exponent already forces divergence of the original
scale from the actual logarithmic representation alone. -/
theorem scaleEscapeNoncritical (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R) (h:ℂ→ℝ) (γ:ℝ) (hγ:γ< -1) :
    Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop := by
  let d:ℝ := (γ+1)/2
  have hd:d<0:=by dsimp [d]; linarith
  have hrat:=normalizationConstantRatioLimit μ h0 R hμ h
  have hcoeff:∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,γ+1+normalizationConstant μ h r.val/Real.log r.val≤d:=by
    filter_upwards [hrat.eventually_lt_const (show 0< -d by linarith)] with r hr
    dsimp [d] at *; linarith
  have he: Tendsto (fun r:{r:ℝ // 0<r}=>Real.exp (d*Real.log r.val)) positiveRadiusFilter atTop:=
    Real.tendsto_exp_atTop.comp (positiveLogAtBot.const_mul_atBot_of_neg hd)
  rw [Filter.tendsto_atTop] at he ⊢
  intro S
  filter_upwards [hcoeff,Filter.tendsto_atBot.mp positiveLogAtBot (-1),he S] with r hc hl hS
  calc
    _≤Real.exp (d*Real.log r.val):=hS
    _≤Real.exp ((γ+1)*Real.log r.val+normalizationConstant μ h r.val):=Real.exp_le_exp.mpr (by
      have hm:=mul_le_mul_of_nonpos_right hc (show Real.log r.val≤0 by linarith)
      rw [add_mul,div_mul_cancel₀ _ (show Real.log r.val≠0 by linarith)] at hm
      linarith)
    _=_:=by
      unfold scaleFactor
      rw [Real.rpow_def_of_pos r.property,←Real.exp_add]
      congr 1
      ring

#print axioms normalizationConstantRatioLimit
#print axioms scaleEscapeNoncritical
end
end LuRowlettLogPotential
