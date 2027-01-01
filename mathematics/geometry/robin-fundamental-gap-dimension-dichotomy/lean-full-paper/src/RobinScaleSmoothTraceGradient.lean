import RobinScaleSmoothEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000

theorem scale_smooth_partial_sq (K : CenteredRegion dim) (a : ℝ) (ha : 0<a)
    (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) (i : Fin dim) :
    ‖partialMap (scaledRegion K.region a ha).carrier i
      (H1SmoothValue _ (scaleSmoothFun a f) (scale_smooth_contDiff a hf)).val‖^2 =
      (a^dim*a⁻¹^2)*‖partialMap K.region.carrier i (H1SmoothValue _ f hf).val‖^2 := by
  rw [EndoConnected.endo_Lp_norm_sq,EndoConnected.endo_Lp_norm_sq]
  have h0 := H1_smooth_partial_ae (scaledRegion K.region a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf) i
  have h1 := H1_smooth_partial_ae K.region f hf i
  rw [integral_congr_ae (h0.mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz),
    integral_congr_ae (h1.mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz)]
  rw [scale_bulk_integral K.region a ha _
    ((partial_continuous (scale_smooth_contDiff a hf) i).pow 2).measurable]
  simp_rw [scale_smooth_partial a ha hf,mul_pow,integral_const_mul,mul_assoc]

theorem scale_smooth_trace_sq (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    ‖H1Trace (scaledCentered K a ha)
      (H1SmoothValue _ (scaleSmoothFun a f) (scale_smooth_contDiff a hf))‖^2 =
      a^(dim-1)*‖H1Trace K (H1SmoothValue _ f hf)‖^2 := by
  let K' := scaledCentered K a ha
  let g := scaleSmoothFun a f
  have hg := scale_smooth_contDiff a hf
  let u := H1SmoothValue K.region f hf
  let w := H1SmoothValue K'.region g hg
  change ‖H1Trace K' w‖^2=a^(dim-1)*‖H1Trace K u‖^2
  have H0 : ENNReal.ofReal ‖H1Trace K' w‖^2 = ∫⁻ z,ENNReal.ofReal ((H1Trace K' w z)^2) ∂surfaceMeasure K' := by
    convert SharpSteklov.steklov_memLp_norm_lintegral (Lp.memLp (H1Trace K' w)) using 1
    rw [Lp.toLp_coeFn]
  have H1 : ENNReal.ofReal ‖H1Trace K u‖^2 = ∫⁻ z,ENNReal.ofReal ((H1Trace K u z)^2) ∂surfaceMeasure K := by
    convert SharpSteklov.steklov_memLp_norm_lintegral (Lp.memLp (H1Trace K u)) using 1
    rw [Lp.toLp_coeFn]
  have h0 := H1_smooth_trace_ae K' g hg
  have h1 := H1_smooth_trace_ae K f hf
  rw [lintegral_congr_ae (h0.mono fun z hz=>congrArg (fun t : ℝ=>ENNReal.ofReal (t^2)) hz)] at H0
  rw [lintegral_congr_ae (h1.mono fun z hz=>congrArg (fun t : ℝ=>ENNReal.ofReal (t^2)) hz)] at H1
  have H := scaled_surface_lintegral K a ha hd (fun z=>ENNReal.ofReal ((g z)^2))
    (ENNReal.measurable_ofReal.comp (hg.continuous.pow 2).measurable)
  simp only [g,scaleSmoothFun,inv_smul_smul₀ ha.ne'] at H
  -- rewrite both exact squared norms through H0/H1.
  have E := H0.trans (H.trans (congrArg (fun v : ℝ≥0∞=>ENNReal.ofReal (a^(dim-1))*v) H1.symm))
  have E' := congrArg ENNReal.toReal E
  simpa [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal,norm_nonneg,pow_nonneg ha.le] using E'

#print axioms scale_smooth_partial_sq
#print axioms scale_smooth_trace_sq
end RobinFull
