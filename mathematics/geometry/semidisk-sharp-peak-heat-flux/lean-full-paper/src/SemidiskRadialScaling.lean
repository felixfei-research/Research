import SemidiskRadialReadout
import SemidiskGlobalGreenTest
import EndoAffineMeasure
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem radialKernel_scale {R:ℝ} (hR:0<R) :
    radialKernel R=(fun z=>radialKernel 1 (R⁻¹ • z)) := by
  funext z
  unfold radialKernel
  change Real.smoothTransition (1-(z.1^2+z.2^2)/R^2)=Real.smoothTransition (1-((R⁻¹*z.1)^2+(R⁻¹*z.2)^2)/1^2)
  congr 1
  field_simp

theorem radialKernel_scale_partial {R:ℝ} (hR:0<R) (z v:Point) :
    fderiv ℝ (radialKernel R) z v=R⁻¹*fderiv ℝ (radialKernel 1) (R⁻¹ • z) v := by
  rw [radialKernel_scale hR]
  let L:Point→L[ℝ]Point:=(R⁻¹:ℝ) • ContinuousLinearMap.id ℝ Point
  have H:=(((radialKernel_smooth 1).differentiable (by simp) (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  change fderiv ℝ (radialKernel 1 ∘ L) z v=_
  rw [H]
  change fderiv ℝ (radialKernel 1) (R⁻¹ • z) (R⁻¹ • v)=_
  rw [map_smul];rfl

theorem integral_scale_inv {R:ℝ} (hR:0<R) (f:Point→ℝ) (hf:Continuous f):
    (∫ z,f (R⁻¹ • z))=R^2*∫ z,f z := by
  have hP:Measurable (fun z:Point=>R⁻¹ • z):=by fun_prop
  have hmap:Measure.map (fun z:Point=>R⁻¹ • z) volume=ENNReal.ofReal R^2 • (volume:Measure Point) := by
    have he:(fun z:Point=>R⁻¹ • z)=endoAffinePlacement 0 0 R⁻¹:=by funext z;ext <;> simp [endoAffinePlacement]
    rw [he,endo_affine_volume (inv_pos.mpr hR),inv_inv]
  rw [←integral_map hP.aemeasurable (hf.aestronglyMeasurable (μ:=Measure.map _ _)),hmap,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hR.le,smul_eq_mul]

theorem radialMass_scale {R:ℝ} (hR:0<R) : radialMass R=R^2*radialMass 1 := by
  unfold radialMass
  rw [radialKernel_scale hR]
  exact integral_scale_inv hR _ (radialKernel_smooth 1).continuous

theorem radial_partial_integral_scale {R:ℝ} (hR:0<R) (v:Point) :
    (∫ z,|fderiv ℝ (radialKernel R) z v|)=R*(∫ z,|fderiv ℝ (radialKernel 1) z v|) := by
  simp_rw [radialKernel_scale_partial hR,abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  rw [integral_const_mul,integral_scale_inv hR _ (((radialKernel_smooth 1).fderiv_right (by simp):ContDiff ℝ ∞ _).continuous.clm_apply continuous_const).abs]
  field_simp

theorem radial_partial_compact {R:ℝ} (hR:0<R) (v:Point) :
    HasCompactSupport (fun z=>fderiv ℝ (radialKernel R) z v) := (radialKernel_compact hR).fderiv_apply ℝ v

theorem radial_partial_tsupport {R:ℝ} (hR:0<R) (v:Point) :
    tsupport (fun z=>fderiv ℝ (radialKernel R) z v)⊆closedBall 0 R :=
  (closure_mono (fun z hz=>by
    by_contra H
    exact hz (by change fderiv ℝ (radialKernel R) z v=0;rw [Function.notMem_support.mp H];simp))).trans
    ((tsupport_fderiv_subset ℝ).trans (radialKernel_tsupport hR))

#print axioms radialMass_scale
#print axioms radial_partial_integral_scale
#print axioms radial_partial_tsupport
end SemidiskPhysical
