import RobinThinSlicePressure
import RobinThinBulkReadout
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 900000
def thinAxialWeight (k : ℕ) (D x : ℝ) : ℝ :=
  (thinAxialInterval D).indicator (fun x=>(4-2*(shape D x)^2)*2^k) x
theorem thin_axial_weight_nonneg (k : ℕ) {D : ℝ} (hD : 0<D) (x : ℝ) : 0≤thinAxialWeight k D x := by
  by_cases hx : x∈thinAxialInterval D
  · rw [thinAxialWeight,indicator_of_mem hx]
    have H:=shape_bounds hD (show |x|≤D/2 from hx.le)
    exact mul_nonneg (by nlinarith [H.1,H.2,mul_nonneg H.1 (sub_nonneg.mpr H.2)]) (by positivity)
  · simp [thinAxialWeight,indicator_of_notMem hx]
theorem thin_axial_bulk_readout (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (g : ℝ→ℝ) (x : ℝ) :
    thinProjectedSliceReadout k D ε 0 (fun z=>g (z 0)) x=ε^(k+2)*thinAxialWeight k D x*g x := by
  by_cases hx : x∈thinAxialInterval D
  · rw [thin_slice_readout_inside k hD hε hx]
    simp_rw [axial_join_first]
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    change (volume : Measure (Point (k+2))).real (thinSliceRegion k D ε x hD hε hx 0).carrier*g x=_
    have H:=thin_slice_volume_exact k hD hε hx
    change (volume : Measure (Point (k+2))).real (thinSliceRegion k D ε x hD hε hx 0).carrier=_ at H
    rw [H,thinAxialWeight,indicator_of_mem hx]
    ring
  · simp [thinProjectedSliceReadout,thinAxialWeight,indicator_of_notMem hx]
theorem thin_axial_surface_readout (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (g : ℝ→ℝ) (x : ℝ) :
    thinSliceSurfaceReadout k D ε hD hε (fun z=>g (z 0)) x=
      (RobinGap.ratio (k+2) (shape D x)/ε)*(ε^(k+2)*thinAxialWeight k D x*g x) := by
  by_cases hx : x∈thinAxialInterval D
  · have hx' : |x|<D/2:=hx
    rw [thinSliceSurfaceReadout,dif_pos hx']
    simp_rw [axial_join_first]
    rw [integral_const]
    change (surfaceMeasure (thinSliceCentered k D ε x hD hε hx)).real univ*g x=_
    rw [thin_slice_pressure_exact k hD hε hx,thin_slice_volume_exact k hD hε hx,thinAxialWeight,indicator_of_mem hx]
    ring
  · have hx' : ¬|x|<D/2:=hx
    simp [thinSliceSurfaceReadout,thinAxialWeight,indicator_of_notMem hx,dif_neg hx']
theorem thin_axial_bulk_integral (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) {g : ℝ→ℝ} (hg : Continuous g) :
    (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,g (z 0))=
      ε^(k+2)*(∫ x,thinAxialWeight k D x*g x) := by
  have h := (thin_bulk_fubini k hD hε (hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous)).2
  change (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,g (z 0))=∫ x,thinProjectedSliceReadout k D ε 0 (fun z=>g (z 0)) x at h
  simp_rw [thin_axial_bulk_readout k hD hε g] at h
  rw [h]
  simp_rw [mul_assoc,integral_const_mul]
theorem thin_axial_bulk_readout_integrable (k : ℕ) {D : ℝ} (hD : 0<D) {g : ℝ→ℝ} (hg : Continuous g) :
    Integrable (fun x=>thinAxialWeight k D x*g x) := by
  have h := (thin_bulk_fubini k hD (ε:=1) zero_lt_one (hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous)).1
  have he : thinProjectedSliceReadout k D 1 0 (fun z=>g (z 0))=fun x=>thinAxialWeight k D x*g x := by
    funext x
    simpa using thin_axial_bulk_readout k hD (ε:=1) zero_lt_one g x
  change Integrable (thinProjectedSliceReadout k D 1 0 (fun z=>g (z 0))) at h
  rwa [he] at h
#print axioms thin_axial_weight_nonneg
#print axioms thin_axial_bulk_readout
#print axioms thin_axial_surface_readout
#print axioms thin_axial_bulk_integral
#print axioms thin_axial_bulk_readout_integrable
end RobinFull
