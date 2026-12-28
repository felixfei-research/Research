import LuRowlettActualOriginalChartComposition
import LuRowlettActualScaleEscapeGeometry
import LuRowlettActualNormalizationAsymptotic
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

/-- Original coordinate reduction. The closed proof constructs rescaled
coordinate and normal fields, their exact conformal metric, the normal
derivative estimate by Weingarten, the transported signed functional and
energy, and the analytic contradiction. For the critical exponent the
pointwise essential-loop local inverse geometry still must be provided.
The original chart and log representation, weak curvature-vector identity,
Weingarten frame and exterior norm estimate are geometric inputs. -/
theorem actualOriginalChartContradiction {P Q:Type*} [MetricSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f v H:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    (hgeo:γ= -1→∀ L:ℝ,0≤L→∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      ∀ ρ∈annularRadialSet,physicalCircleLength μ h f γ r.val ρ≤ENNReal.ofReal L →
        Nonempty (EssentialCircleGeometry P Q L))
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (X N:Fin 3→ℂ→ℝ)
    (hX:∀ k i,ContinuousOn (X i) ((rad k).val • closedAnnulus))
    (hXd:∀ k i z,z∈(rad k).val • closedAnnulus→DifferentiableAt ℝ (X i) z)
    (hXc:∀ k i,ContinuousOn (fderiv ℝ (X i)) ((rad k).val • closedAnnulus))
    (hN:∀ k i,ContinuousOn (N i) ((rad k).val • closedAnnulus))
    (hNd:∀ k i z,z∈(rad k).val • closedAnnulus→DifferentiableAt ℝ (N i) z)
    (hNc:∀ k i,ContinuousOn (fderiv ℝ (N i)) ((rad k).val • closedAnnulus))
    (hNm:∀ k i,Measurable (fun w=>N i ((rad k).val • w)))
    (hNmx:∀ k i,Measurable (complexPartial (fun w=>N i ((rad k).val • w)) 1))
    (hNmy:∀ k i,Measurable (complexPartial (fun w=>N i ((rad k).val • w)) Complex.I))
    (hv:∀ k,∀ᵐ w∂annulusMeasure,v ((rad k).val • w)=conformalLogFactor μ h γ (((rad k).val:ℂ)*w)-f (((rad k).val:ℂ)*w))
    (hx:∀ k,∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector X 1 ((rad k).val • w)‖^2=Real.exp (2*v ((rad k).val • w)))
    (hy:∀ k,∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector X Complex.I ((rad k).val • w)‖^2=Real.exp (2*v ((rad k).val • w)))
    (hxy:∀ k,∀ᵐ w∂annulusMeasure,⟪actualClassicalGradientVector X 1 ((rad k).val • w),actualClassicalGradientVector X Complex.I ((rad k).val • w)⟫_ℝ=0)
    (hUnit:∀ k,∀ᵐ w∂annulusMeasure,‖(WithLp.toLp 2 (fun i=>N i ((rad k).val • w)):Vector3)‖=1)
    (B:ℝ) (hFrame:∀ k,∀ᵐ w∂annulusMeasure,∃ U V:Vector3,∃ b11 b12 b21 b22:ℝ,
      ‖U‖=1 ∧ ‖V‖=1 ∧ ⟪U,V⟫_ℝ=0 ∧
      actualClassicalGradientVector N 1 ((rad k).val • w)=Real.exp (v ((rad k).val • w)) • (b11 • U+b12 • V) ∧
      actualClassicalGradientVector N Complex.I ((rad k).val • w)=Real.exp (v ((rad k).val • w)) • (b21 • U+b22 • V) ∧
      b11^2+b12^2+b21^2+b22^2≤B^2)
    (c:ℝ) (ω:ℕ→ℝ) (hω:Tendsto ω atTop (𝓝 0)) (hω0:∀ k,0≤ω k)
    (hLap:∀ (k:ℕ) (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in (rad k).val • annulus,complexPartial (X i) 1 z*originalChartTestX (rad k).val T z)+
      (∫ z in (rad k).val • annulus,complexPartial (X i) Complex.I z*originalChartTestY (rad k).val T z)=
        c*(∫ z in (rad k).val • annulus,H z*N i z*originalChartTest (rad k).val T z*Real.exp (2*v z)))
    (hexterior:∀ (k:ℕ) (S:AnnularSmoothTest),|chartSignedFunctional H v (rad k).val S|≤ω k*Real.sqrt (chartH1Energy v (rad k).val S)):
    False := by
  have hγ:γ≤0:=by linarith
  have hscale:Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop:=by
    rcases lt_or_eq_of_le hhi with hlt|he
    · exact scaleEscapeNoncritical μ h0 R hμ h γ hlt
    · exact scaleEscapeFromPointwiseGeometry μ h0 R hμ h f hm hc fm fc hf0 γ hγ (hgeo he)
  let s:=fun k=>scaleFactor μ h γ (rad k).val
  let F:=fun k i=>rescaledCoordinate (X i) (rad k).val (s k)
  let G:=fun k i w=>N i ((rad k).val • w)
  have hs:∀ k,0<s k:=by intro k;exact mul_pos (Real.rpow_pos_of_pos (rad k).property _) (Real.exp_pos _)
  have hFr:=fun k i=>rescaledCoordinateRegular (X i) (rad k).val (s k) (hX k i) (hXd k i) (hXc k i)
  have hGr:=fun k i=>rescaledNormalRegular (N i) (rad k).val (hN k i) (hNd k i) (hNc k i)
  have hXd':∀ k,∀ᵐ w∂annulusMeasure,∀ i,DifferentiableAt ℝ (X i) ((rad k).val • w):=by
    intro k
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw i
    exact hXd k i _ (smul_mem_smul_set (annulusSubsetClosedAnnulus hw))
  have hNd':∀ k,∀ᵐ w∂annulusMeasure,∀ i,DifferentiableAt ℝ (N i) ((rad k).val • w):=by
    intro k
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw i
    exact hNd k i _ (smul_mem_smul_set (annulusSubsetClosedAnnulus hw))
  have hMetrics:=fun k=>rescaledChartMetric μ h f γ (rad k).val (rad k).property X v (hXd' k) (hv k) (hx k) (hy k) (hxy k)
  have hBounds:=fun k i=>originalChartNormalBounds μ h f v γ (rad k).val B (rad k).property N (hNd' k) (hUnit k) (hv k) (hFrame k) i
  have hω':Tendsto (fun k=>|c| * ω k) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul hω
  have hsmall:=originalChartSmallResidualAlongSequence μ h0 R hμ h f hm hc fm fc hf0 γ hγ B rad hrad hscale (fun k=>|c| * ω k) hω'
    (fun k=>mul_nonneg (abs_nonneg _) (hω0 k)) F G hNm hNmx hNmy
    (fun k i=>(hBounds k i).1) (fun k i=>(hBounds k i).2) (by
      intro k i T
      exact actualRescaledSignedDualFromOriginalChart (X i) (N i) H v (unsmoothedNormalizedMetric μ h f γ (rad k).val)
        (rad k).val (s k) c (ω k) (rad k).property (hs k) (hω0 k)
        (chartMetricFromLog μ h f v γ (rad k).val (hv k)) ((hXd' k).mono (fun w hw=>hw i))
        (hGr k i).1 (hGr k i).2.1 (hGr k i).2.2 (hLap k i) (hexterior k) T)
  exact actualClassicalDataAnnularContradiction μ h0 R hμ h f hm hc fm fc hf0 γ hlo hhi rad hrad F
    (fun k i=>(hFr k i).1) (fun k i=>(hFr k i).2.1) (fun k i=>(hFr k i).2.2) hsmall
    (fun k=>(hMetrics k).1) (fun k=>(hMetrics k).2.1) (fun k=>(hMetrics k).2.2)

#print axioms actualOriginalChartContradiction
end
end LuRowlettLogPotential
