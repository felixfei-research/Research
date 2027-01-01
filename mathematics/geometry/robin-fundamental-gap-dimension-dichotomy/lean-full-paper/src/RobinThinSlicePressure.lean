import RobinThinSliceScale
import RobinThinSliceVolumeBound
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
theorem scaled_surface_real_total {dim : ℕ} [Nontrivial (Point dim)] (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) :
    (surfaceMeasure (scaledCentered K a ha)).real univ=a^(dim-1)*(surfaceMeasure K).real univ := by
  have H:=scaled_surface_lintegral K a ha hd (fun _=>1) measurable_const
  simp only [lintegral_const,one_mul] at H
  unfold Measure.real
  rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
theorem thin_slice_volume_exact (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) :
    (volume : Measure (Point (k+2))).real (thinSliceCentered k D ε x hD hε hx).region.carrier=
      ε^(k+2)*(4-2*(shape D x)^2)*2^k := by
  change (volume : Measure (Point (k+2))).real (thinSliceRegion k D ε x hD hε hx 0).carrier=_
  rw [thin_slice_volume_real k hD hε hx le_rfl]
  unfold thinSliceVolPolynomial thinSliceA
  simp only [mul_zero,add_zero,mul_pow,pow_succ]
  ring
theorem thin_slice_pressure_exact (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) :
    (surfaceMeasure (thinSliceCentered k D ε x hD hε hx)).real univ=
      (RobinGap.ratio (k+2) (shape D x)/ε)*
        (volume : Measure (Point (k+2))).real (thinSliceCentered k D ε x hD hε hx).region.carrier := by
  let a:=shape D x
  let K:=crossCutCentered k a (shape_bounds hD hx.le).2
  have hS : (surfaceMeasure (thinSliceCentered k D ε x hD hε hx)).real univ=
      ε^(k+1)*(surfaceMeasure K).real univ := by
    rw [thin_slice_centered_scale k hD hε hx,scaled_surface_real_total _ _ hε (by omega)]
    rfl
  have hV : (BulkMeasure K.region.carrier).real univ=(4-2*a^2)*2^k :=
    cross_cut_volume_real k (shape_bounds hD hx.le).1 (shape_bounds hD hx.le).2
  have hVpos : 0<(BulkMeasure K.region.carrier).real univ := by
    rw [hV]
    have h:=shape_bounds hD hx.le
    have hb : 0<4-2*a^2 := by dsimp [a]; nlinarith [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    positivity
  have hP:=actual_cross_cut_pressure k (shape_bounds hD hx.le).1 (shape_bounds hD hx.le).2
  change (surfaceMeasure K).real univ/(BulkMeasure K.region.carrier).real univ=RobinGap.ratio (k+2) a at hP
  rw [div_eq_iff hVpos.ne'] at hP
  rw [hS,hP,hV,thin_slice_volume_exact k hD hε hx]
  change ε^(k+1)*(RobinGap.ratio (k+2) a*((4-2*a^2)*2^k))=RobinGap.ratio (k+2) a/ε*(ε^(k+2)*(4-2*a^2)*2^k)
  field_simp
  ring
#print axioms scaled_surface_real_total
#print axioms thin_slice_volume_exact
#print axioms thin_slice_pressure_exact
end RobinFull
