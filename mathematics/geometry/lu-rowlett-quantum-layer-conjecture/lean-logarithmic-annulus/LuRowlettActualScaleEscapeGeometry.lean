import LuRowlettCompactLoopObstruction
open MeasureTheory Set Filter Metric Real ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- The remaining geometric information for a bounded-length essential
coordinate circle: a length-controlled parameterization in the intrinsic
metric, a tangent-plane projection with pointwise local inverse estimates, and
essentiality in the far-out ball. No path-lifting or contraction claim is a
field of this witness. -/
structure EssentialCircleGeometry (X Y:Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L:ℝ) where
  base : X
  loop : ℝ→X
  projection : X→Y
  lipschitz : ∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (loop t) (loop u)≤L*|t-u|
  start : loop 0=base
  finish : loop 1=base
  projection_nonexpansive : ∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,
    dist (projection (loop t)) (projection (loop u))≤dist (loop t) (loop u)
  projection_continuous : Continuous projection
  projected_loop_continuous : Continuous (projection ∘ loop)
  compact_intrinsic_ball : IsCompact (closedBall base (4*L+1))
  local_inverse : ∀ x∈closedBall base (4*L+1),Nonempty (PointInverseChart projection x)
  essential : essentialInBall base (2*L) loop

theorem essentialCircleGeometryImpossible {X Y:Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L:ℝ) (hL:0≤L) :
    ¬Nonempty (EssentialCircleGeometry X Y L) := by
  rintro ⟨G⟩
  exact boundedEssentialLoopImpossible G.projection G.base L hL G.loop G.lipschitz G.start G.finish
    G.projection_nonexpansive G.projection_continuous G.projected_loop_continuous
    G.compact_intrinsic_ball G.local_inverse G.essential

/-- Scale escape for the original normalized conformal metric, once the
geometric construction of the pointwise local inverse charts and essential
coordinate circle parameterizations is available. In particular no uniform
inverse radius, path lift, continuous family of lifts or endpoint closure is
assumed. -/
theorem scaleEscapeFromPointwiseGeometry {X Y:Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0)
    (hgeo:∀ L:ℝ,0≤L→∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      ∀ ρ∈annularRadialSet,physicalCircleLength μ h f γ r.val ρ≤ENNReal.ofReal L →
        Nonempty (EssentialCircleGeometry X Y L)) :
    Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop := by
  apply scaleEscapeFromNoBoundedCircles μ h0 R hμ h f hm hc fm fc hf0 γ hγ
  intro M hM
  filter_upwards [hgeo M.toReal ENNReal.toReal_nonneg] with r hr
  intro ρ hρ
  apply lt_of_not_ge
  intro hbad
  have hM':ENNReal.ofReal M.toReal=M:=ENNReal.ofReal_toReal hM.ne
  exact essentialCircleGeometryImpossible M.toReal ENNReal.toReal_nonneg (hr ρ hρ (by rwa [hM']))

#print axioms essentialCircleGeometryImpossible
#print axioms scaleEscapeFromPointwiseGeometry
end
end LuRowlettLogPotential
