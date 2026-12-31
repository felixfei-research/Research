import SemidiskActualNormalTrace
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal
namespace SemidiskPhysical

def euclideanSurface (Ω:Set Point):Measure Plane:=
  (Measure.hausdorffMeasure 1).restrict (physicalCoord ⁻¹' frontier Ω)

theorem actual_surface_map (Ω:Set Point) :
    Measure.map euclideanCoordinates (euclideanSurface Ω)=euclideanBoundaryMeasure Ω := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply euclideanCoordinates.measurable hS,euclideanSurface,
    Measure.restrict_apply (euclideanCoordinates.measurable hS),euclideanBoundaryMeasure,
    Measure.restrict_apply hS,Measure.map_apply euclideanCoordinates.measurable (hS.inter isClosed_frontier.measurableSet)]
  rfl

theorem actual_flux_density_full {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    let μ:=greenBoundaryMeasure ho hb hn hconv u hu
    let σ:=euclideanBoundaryMeasure Ω
    let g:=actualNormalFlux ho hb hn hconv u hu
    μ=σ.withDensity (fun p=>ENNReal.ofReal (g p)) ∧
      ∀ f:Point→ℝ,(∫ p,f p ∂μ)=∫ p,g p*f p ∂σ := by
  let μ:=greenBoundaryMeasure ho hb hn hconv u hu
  let σ:=euclideanBoundaryMeasure Ω
  let g:=actualNormalFlux ho hb hn hconv u hu
  letI:IsFiniteMeasure σ:=actual_boundary_measure_finite ho hb hn hconv
  obtain ⟨B,hB,hdom⟩:=greenMeasure_euclidean_dom ho hb hn hconv u hu
  have hdom':μ≤ENNReal.ofReal B • σ:=hdom
  have hac:μ≪σ:=Measure.absolutelyContinuous_of_le_smul hdom'
  letI:IsFiniteMeasure μ:=⟨(hdom' univ).trans_lt (by rw [Measure.smul_apply,smul_eq_mul];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _))⟩
  have hD:=Measure.withDensity_rnDeriv_eq μ σ hac
  refine ⟨?_,fun f=>?_⟩
  · change μ=σ.withDensity (fun p=>ENNReal.ofReal (g p))
    refine hD.symm.trans ?_
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top μ σ] with p hp
    change μ.rnDeriv σ p=ENNReal.ofReal ((μ.rnDeriv σ p).toReal)
    exact (ENNReal.ofReal_toReal hp.ne).symm
  · exact (integral_rnDeriv_smul (f:=f) hac).symm

theorem actual_flux_integral_plane {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    (f:Point→ℝ) (hf:Measurable f) :
    (∫ p,f p ∂greenBoundaryMeasure ho hb hn hconv u hu)=
      ∫ z,actualNormalFlux ho hb hn hconv u hu (euclideanCoordinates z)*f (euclideanCoordinates z)
        ∂euclideanSurface Ω := by
  rw [(actual_flux_density_full ho hb hn hconv u hu).2 f,←actual_surface_map Ω]
  exact integral_map euclideanCoordinates.measurable.aemeasurable
    (((actualNormalFlux_spec ho hb hn hconv u hu).1.mul hf).aestronglyMeasurable)

#print axioms actual_surface_map
#print axioms actual_flux_density_full
#print axioms actual_flux_integral_plane
end SemidiskPhysical
