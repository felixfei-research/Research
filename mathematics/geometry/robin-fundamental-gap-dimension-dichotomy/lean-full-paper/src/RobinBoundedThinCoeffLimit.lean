import RobinThinFiberGeometryLimit
import RobinBoundedThinLimitColumn
import RobinMulLpConvergence
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem bounded_thin_width_trim (K : DiameterAlignedBody) {a x : ℝ} (ha : 0<a) (hx : x∈Icc a (1-a)) :
    a≤boundedThinWidth K x := by
  have hI : x∈Ioo (0:ℝ) 1:=⟨ha.trans_le hx.1,by linarith [hx.2]⟩
  have hW:=aligned_width_trim_bound K ha hx
  have he:=(aligned_thickness_spec K).2.1
  unfold boundedThinWidth alignedWidthExt alignedRoofExt alignedFloorExt
  simp only [Set.piecewise,hI,if_true]
  exact (le_div_iff₀ he).mpr hW
theorem bounded_thin_axial_coeff_bound (K : DiameterAlignedBody) {g : ℝ→ℝ} {a C : ℝ}
    (ha : 0<a) (hC : 0≤C) (hb : ∀ x,|g x|≤C) (hs : ∀ x∉Icc a (1-a),g x=0) (x : ℝ) :
    |boundedThinAxialCoeff K g x|≤2*C/a := by
  unfold boundedThinAxialCoeff
  by_cases hx : x∈Icc a (1-a)
  · have hW:=bounded_thin_width_trim K ha hx
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (ha.trans_le hW)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x) (by norm_num)) (ha.trans_le hW).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hC) ha hW)
  · rw [hs x hx,mul_zero,zero_div,abs_zero]
    positivity
theorem bounded_thin_width_ae_limit (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume:Measure ℝ),Tendsto (fun n=>boundedThinWidth (D n) x) atTop (𝓝 (planarSliceIntegral K (fun _=>1) x)) := by
  have H:=convex_fiber_width_ae_limit (fun n=>boundedThinRegion (D n)) K
    (fun n z hz=>(bounded_thin_region_box (D n) hz).2)
    (fun z hz=>((bounded_thin_limit_box D K h).1 z hz).2) h
  simpa only [bounded_thin_width_readout] using H
def boundedLimitCoeff (K : Region 2) (g : ℝ→ℝ) (x : ℝ) :=
  2*g x/(planarSliceIntegral K (fun _=>1) x)
theorem bounded_limit_coeff_measurable (K : Region 2) {g : ℝ→ℝ} (hg : Measurable g) :
    Measurable (boundedLimitCoeff K g) :=
  (hg.const_mul 2).div (planar_slice_measurable K measurable_const)
theorem bounded_thin_coeff_ae_limit (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {g : ℝ→ℝ} {a : ℝ} (ha : 0<a) (hs : ∀ x∉Icc a (1-a),g x=0) :
    ∀ᵐ x ∂(volume:Measure ℝ),Tendsto (fun n=>boundedThinAxialCoeff (D n) g x) atTop (𝓝 (boundedLimitCoeff K g x)) := by
  filter_upwards [bounded_thin_width_ae_limit D K h] with x hx
  by_cases hX : x∈Icc a (1-a)
  · have hW := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=a)) hx (Eventually.of_forall fun n=>(bounded_thin_width_trim (D n) ha hX))
    exact tendsto_const_nhds.div hx (ha.trans_le hW).ne'
  · simp [boundedThinAxialCoeff,boundedLimitCoeff,hs x hX,tendsto_const_nhds]
theorem planar_axial_ae_global (A : Region 2) {p : ℝ→Prop} (h : ∀ᵐ x ∂(volume:Measure ℝ),p x) :
    ∀ᵐ z ∂BulkMeasure A.carrier,p (euclideanX z) := by
  have H : ∀ᵐ z : ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),p z.1:=Measure.quasiMeasurePreserving_fst.ae h
  exact ae_restrict_of_ae (s:=A.carrier) (euclideanCoordinates_volumePreserving.quasiMeasurePreserving.ae H)
#print axioms bounded_thin_width_trim
#print axioms bounded_thin_axial_coeff_bound
#print axioms bounded_thin_width_ae_limit
#print axioms bounded_limit_coeff_measurable
#print axioms bounded_thin_coeff_ae_limit
#print axioms planar_axial_ae_global
end RobinFull
