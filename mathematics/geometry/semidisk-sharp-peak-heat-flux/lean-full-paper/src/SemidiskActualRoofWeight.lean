import SemidiskPhysicalFluxMeasure
import SemidiskRoofLocalBoundary
import SemidiskLebesgueScaledDensity
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

def actualEuclideanFlux {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (z:Plane):ℝ:=
  actualNormalFlux ho hb hn hconv u hu (euclideanCoordinates z)

def actualRoofWeight {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) (e t:ℝ):ℝ:=
  ((curveSurfacePullback (actualRoofCurve P e) (actualRoofAbscissa P) (roofTrim e)).rnDeriv volume t).toReal*
  actualEuclideanFlux ho hb hn hconv u hu (actualRoofCurve P e t)

theorem actualEuclideanFlux_integrable {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    Integrable (actualEuclideanFlux ho hb hn hconv u hu) (euclideanSurface Ω) := by
  obtain ⟨hm,hpos,⟨B,hB,hBound⟩,_⟩:=actualNormalFlux_spec ho hb hn hconv u hu
  let σ:=euclideanBoundaryMeasure Ω
  let g:=actualNormalFlux ho hb hn hconv u hu
  letI:IsFiniteMeasure σ:=actual_boundary_measure_finite ho hb hn hconv
  have hI:Integrable g σ:=by
    apply Integrable.mono' (integrable_const B) hm.aestronglyMeasurable
    filter_upwards [hBound] with p hp
    simpa [Real.norm_eq_abs,abs_of_nonneg (hpos p)] using hp
  have H:Integrable g (Measure.map euclideanCoordinates (euclideanSurface Ω)):=by
    rwa [actual_surface_map Ω]
  exact (integrable_map_measure hm.aestronglyMeasurable euclideanCoordinates.measurable.aemeasurable).1 H

theorem actualRoofWeight_integrable {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    Integrable (actualRoofWeight ho hb hn hconv u hu P e) volume := by
  let G:=actualEuclideanFlux ho hb hn hconv u hu
  have hG:Measurable G:=((actualNormalFlux_spec ho hb hn hconv u hu).1).comp euclideanCoordinates.measurable
  have hI:=actualEuclideanFlux_integrable ho hb hn hconv u hu
  have hJ:IntegrableOn G (actualRoofCurve P e '' roofTrim e) (Measure.hausdorffMeasure 1):=
    hI.mono_measure (Measure.restrict_mono (roofCurve_frontier P he) le_rfl)
  exact curve_pullback_integrable isCompact_Icc (roofCurve_lip P he) (roofAbscissa_measurable P)
    (roofCurve_measurable P he) (fun x hx=>roofCurve_inv P hx) G hG hJ

theorem actualRoofWeight_boundary_integral {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e)
    (f:Plane→ℝ) (hf:Measurable f) :
    (∫ z in actualRoofCurve P e '' roofTrim e,actualEuclideanFlux ho hb hn hconv u hu z*f z
        ∂Measure.hausdorffMeasure 1)=
    ∫ t,actualRoofWeight ho hb hn hconv u hu P e t*f (actualRoofCurve P e t) := by
  let G:=actualEuclideanFlux ho hb hn hconv u hu
  have hG:Measurable G:=((actualNormalFlux_spec ho hb hn hconv u hu).1).comp euclideanCoordinates.measurable
  change (∫ z in actualRoofCurve P e '' roofTrim e,G z*f z ∂Measure.hausdorffMeasure 1)=_
  rw [curve_pullback_integral (I:=roofTrim e) isCompact_Icc (roofCurve_lip P he) (roofAbscissa_measurable P)
      (roofCurve_measurable P he) (fun x hx=>roofCurve_inv P hx) (fun z=>G z*f z) (hG.mul hf)]
  apply integral_congr_ae
  filter_upwards with t
  unfold actualRoofWeight
  ring

theorem actualRoofWeight_AE {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo e (1-e)→∀ m:ℝ,HasDerivAt P.body.roof m t →
      actualRoofWeight ho hb hn hconv u hu P e t=
        (P.D*graphSpeed m)*actualEuclideanFlux ho hb hn hconv u hu (actualRoofCurve P e t) := by
  filter_upwards [roofCurve_density P he] with t ht hti m hm
  unfold actualRoofWeight
  rw [ht hti m hm]

#print axioms actualEuclideanFlux_integrable
#print axioms actualRoofWeight_integrable
#print axioms actualRoofWeight_boundary_integral
#print axioms actualRoofWeight_AE
end SemidiskPhysical
