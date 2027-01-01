import RobinThinReflectionH1
import RobinScalePhysicalForm
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
def thinReflectTracePull (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    TraceL2 (thinPhysicalCentered k D ε hD hε)→L[ℝ]TraceL2 (thinPhysicalCentered k D ε hD hε) :=
  measurePullCLM _ _ (thinPhysicalReflection k) (thinPhysicalReflection k).measurable (C:=1) zero_le_one
    (by simpa using (thin_reflection_surface k hD hε).map_eq)
theorem thin_reflect_trace_pull_ae (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : TraceL2 (thinPhysicalCentered k D ε hD hε)) :
    (thinReflectTracePull k D ε hD hε u : Point (k+3)→ℝ)=ᵐ[surfaceMeasure (thinPhysicalCentered k D ε hD hε)]
      u∘thinPhysicalReflection k :=
  measure_pull_ae _ _ (thinPhysicalReflection k) (thinPhysicalReflection k).measurable zero_le_one
    (by simpa using (thin_reflection_surface k hD hε).map_eq) u
theorem thin_reflect_trace_pull_norm_sq (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : TraceL2 (thinPhysicalCentered k D ε hD hε)) :
    ‖thinReflectTracePull k D ε hD hε u‖^2=‖u‖^2 := by
  unfold thinReflectTracePull
  simpa using measure_pull_norm_sq _ _ (thinPhysicalReflection k) (thinPhysicalReflection k).measurable
    (C:=1) zero_le_one (by simpa using (thin_reflection_surface k hD hε).map_eq) u
theorem thin_reflect_H1_trace_smooth (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {f : Point (k+3)→ℝ} (hf : ContDiff ℝ 1 f) :
    H1Trace (thinPhysicalCentered k D ε hD hε) (thinReflectH1 k D ε hD hε (H1SmoothValue _ f hf))=
      thinReflectTracePull k D ε hD hε (H1Trace (thinPhysicalCentered k D ε hD hε) (H1SmoothValue _ f hf)) := by
  let K:=thinPhysicalCentered k D ε hD hε
  let g:=f∘thinPhysicalReflection k
  have hg : ContDiff ℝ 1 g:=hf.comp (thinReflectionCLM k).contDiff
  rw [thin_reflect_H1_smooth k hD hε hf]
  apply Lp.ext
  filter_upwards [H1_smooth_trace_ae K g hg,
    thin_reflect_trace_pull_ae k hD hε (H1Trace K (H1SmoothValue K.region f hf)),
    (thin_reflection_surface k hD hε).quasiMeasurePreserving.ae_eq_comp (H1_smooth_trace_ae K f hf)] with z h1 h2 h3
  exact h1.trans (h3.symm.trans h2.symm)
theorem thin_reflect_H1_trace (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) :
    H1Trace (thinPhysicalCentered k D ε hD hε) (thinReflectH1 k D ε hD hε u)=
      thinReflectTracePull k D ε hD hε (H1Trace (thinPhysicalCentered k D ε hD hε) u) := by
  let K:=thinPhysicalCentered k D ε hD hε
  let A:=(H1Trace K).comp (thinReflectH1 k D ε hD hε)
  let B:=(thinReflectTracePull k D ε hD hε).comp (H1Trace K)
  obtain ⟨f,hf,hlim⟩:=H1_smooth_dense_sequence K.region u
  have H1:=A.continuous.continuousAt.tendsto.comp hlim
  have H2:=B.continuous.continuousAt.tendsto.comp hlim
  have he (n : ℕ) : A (H1SmoothValue K.region (f n) (hf n))=B (H1SmoothValue K.region (f n) (hf n)) :=
    thin_reflect_H1_trace_smooth k hD hε (hf n)
  exact tendsto_nhds_unique H1 (H2.congr (fun n=>(he n).symm))
theorem thin_reflect_H1_Q (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (β : ℝ)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) :
    robinActualQ (thinPhysicalCentered k D ε hD hε) β (thinReflectH1 k D ε hD hε u)=
      robinActualQ (thinPhysicalCentered k D ε hD hε) β u := by
  let K:=thinPhysicalCentered k D ε hD hε
  let v:=thinReflectH1 k D ε hD hε u
  have hG (i : Fin (k+3)) : ‖partialMap K.region.carrier i v.val‖^2=‖partialMap K.region.carrier i u.val‖^2 := by
    have H:=thin_reflect_H1_partial k hD hε u i
    change partialMap K.region.carrier i v.val=thinReflectSign k i•thinReflectPull k D ε hD hε (partialMap K.region.carrier i u.val) at H
    rw [H,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,thin_reflect_sign_sq,one_mul,thin_reflect_pull_norm_sq k hD hε]
  change robinActualQ K β v=robinActualQ K β u
  unfold robinActualQ
  simp_rw [hG]
  have hT:=thin_reflect_H1_trace k hD hε u
  change H1Trace K v=thinReflectTracePull k D ε hD hε (H1Trace K u) at hT
  rw [hT,thin_reflect_trace_pull_norm_sq k hD hε]

#print axioms thin_reflect_trace_pull_ae
#print axioms thin_reflect_trace_pull_norm_sq
#print axioms thin_reflect_H1_trace_smooth
#print axioms thin_reflect_H1_trace
#print axioms thin_reflect_H1_Q
end RobinFull
