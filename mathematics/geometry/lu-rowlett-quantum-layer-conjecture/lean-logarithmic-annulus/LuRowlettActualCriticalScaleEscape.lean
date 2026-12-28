import LuRowlettActualProperGeodesicMetric
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- Unnormalized original surface data for the circle and its far-out
neighborhood. Neither a contraction obstruction, a bounded inverse chart,
nor any normalized scale or length conclusion is a field. -/
structure FarOutCircleData {P E Q:Type*} [MetricSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (emb:P→E) (chart:OpenPartialHomeomorph P ℂ) (μ:SignedMeasure ℂ)
    (h f v:ℂ→ℝ) (γ r ρ L:ℝ) (N:P→E) where
  chart_circle : ∀ θ∈Icc (-Real.pi) Real.pi,r • polarPoint ρ θ∈chart.target
  chart_differentiable : ∀ z∈chart.target,DifferentiableAt ℝ (emb ∘ chart.symm) z
  chart_continuous_derivative : ContinuousOn (fderiv ℝ (emb ∘ chart.symm)) chart.target
  chart_conformal : ∀ θ∈Icc (-Real.pi) Real.pi,∀ u,‖fderiv ℝ (emb ∘ chart.symm) (r • polarPoint ρ θ) u‖=
        Real.exp (v (r • polarPoint ρ θ))*‖u‖
  log_representation : ∀ θ∈Ioo (-Real.pi) Real.pi,v (r • polarPoint ρ θ)=
      conformalLogFactor μ h γ ((r:ℂ)*polarPoint ρ θ)-f ((r:ℂ)*polarPoint ρ θ)
  B : ℝ
  B_nonneg : 0≤B
  B_small : B*(4*L+2)≤1/2
  base_normal_unit : ‖N (chart.symm (originalCirclePoint r ρ 0))‖=1
  I : Q→ₗᵢ[ℝ]E
  pr : E→L[ℝ]Q
  projection_identity : ∀ w,I (pr w)=normalProjectionCLM (N (chart.symm (originalCirclePoint r ρ 0))) w
  end_ball : closedBall (chart.symm (originalCirclePoint r ρ 0)) (2*L)⊆chart.source
  punctured : ∀ z∈chart.target,z≠0
  normal_geod : ∀ u∈closedBall (chart.symm (originalCirclePoint r ρ 0)) (4*L+2),∃ (path:ℝ→P) (D:ℝ→E),
    path 0=chart.symm (originalCirclePoint r ρ 0) ∧
    path (dist u (chart.symm (originalCirclePoint r ρ 0)))=u ∧
    (∀ t∈Icc (0:ℝ) (dist u (chart.symm (originalCirclePoint r ρ 0))),
      HasDerivWithinAt (N ∘ path) (D t) (Icc 0 (dist u (chart.symm (originalCirclePoint r ρ 0)))) t) ∧
    (∀ t∈Icc (0:ℝ) (dist u (chart.symm (originalCirclePoint r ρ 0))),‖D t‖≤B)
  local_chart : ∀ x∈closedBall (chart.symm (originalCirclePoint r ρ 0)) (4*L+1),∃ C:OpenPartialHomeomorph P Q,
    x∈C.source ∧ C.source⊆closedBall (chart.symm (originalCirclePoint r ρ 0)) (4*L+2) ∧
    (∀ z∈C.target,ContDiffAt ℝ 1 (emb ∘ C.symm) z) ∧
    (∀ z∈C.target,Function.Injective (fderiv ℝ (emb ∘ C.symm) z)) ∧
    (∀ z∈C.target,∀ v,⟪(fderiv ℝ (emb ∘ C.symm) z) v,N (C.symm z)⟫_ℝ=0)

theorem farOutCircleDataEssentialGeometry {P E Q:Type*} [MetricSpace P] [ProperSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [CompleteSpace Q]
    (emb:P→E) (hlen:IntrinsicLengthControlled emb)
    (hEmb:∀ p q,dist (emb p) (emb q)≤dist p q)
    (chart:OpenPartialHomeomorph P ℂ) (μ:SignedMeasure ℂ) (h f v:ℂ→ℝ)
    (γ r ρ L:ℝ) (hr:0<r) (hρ:0<ρ) (hL:0≤L) (N:P→E)
    (G:FarOutCircleData (Q:=Q) emb chart μ h f v γ r ρ L N)
    (hLen:physicalCircleLength μ h f γ r ρ≤ENNReal.ofReal L):
    Nonempty (EssentialCircleGeometry P Q L):=
  farOutCircleGeometry emb hlen hEmb chart μ h f v γ r ρ hr hρ G.chart_circle
    G.chart_differentiable G.chart_continuous_derivative G.chart_conformal G.log_representation
    L hL hLen N G.B G.B_nonneg G.B_small _ rfl G.base_normal_unit
    G.I G.pr G.projection_identity G.end_ball G.punctured G.normal_geod G.local_chart

/-- Critical scale escape from original circle-chart and far-out local
surface geometry. The proof now constructs compact intrinsic balls,
arclength circles, metric inverse charts, and actual winding contradiction. -/
theorem scaleEscapeFromFarOutSurfaceData {P E Q:Type*} [MetricSpace P] [CompleteSpace P] [LocallyCompactSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [CompleteSpace Q]
    (hsplit:GeodesicDistanceSplit P) (emb:P→E) (hlen:IntrinsicLengthControlled emb)
    (hEmb:∀ p q,dist (emb p) (emb q)≤dist p q)
    (chart:OpenPartialHomeomorph P ℂ) (N:P→E)
    (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f v:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0)
    (hdata:∀ L:ℝ,0≤L→∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      ∀ ρ∈annularRadialSet,Nonempty (FarOutCircleData (Q:=Q) emb chart μ h f v γ r.val ρ L N)):
    Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop:=by
  letI:ProperSpace P:=properFromCompleteLocalCompactGeodesic hsplit
  apply scaleEscapeFromPointwiseGeometry (X:=P) (Y:=Q) μ h0 R hμ h f hm hc fm fc hf0 γ hγ
  intro L hL
  filter_upwards [hdata L hL] with r hr
  intro ρ hρ hLen
  obtain ⟨G⟩:=hr ρ hρ
  exact farOutCircleDataEssentialGeometry emb hlen hEmb chart μ h f v γ r.val ρ L r.property
    (zero_lt_one.trans hρ.1) hL N G hLen

#print axioms farOutCircleDataEssentialGeometry
#print axioms scaleEscapeFromFarOutSurfaceData
end
end LuRowlettLogPotential
