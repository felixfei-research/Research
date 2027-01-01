import RobinMeanZeroDecompose
import RobinSurfaceIntrinsic
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
def boundaryTest (K : CenteredRegion dim) (i : Fin dim) (φ : Point dim→ℝ) (x : Point dim) :=
  φ x * outwardCovector K.region K.center x (EuclideanSpace.single i (1:ℝ))
theorem boundary_test_memLp (K : CenteredRegion dim) (i : Fin dim) {φ : Point dim→ℝ}
    (hφ : Continuous φ) : MemLp (boundaryTest K i φ) 2 (surfaceMeasure K) := by
  have hm : Measurable (boundaryTest K i φ) := hφ.measurable.mul
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1:ℝ))).continuous.measurable.comp
      (outward_covector_measurable K.region K.center))
  obtain ⟨M,hM⟩ := (K.region.compactClosure.image hφ).isBounded.exists_norm_le
  apply MemLp.of_bound hm.aestronglyMeasurable (M*‖EuclideanSpace.single i (1:ℝ)‖)
  filter_upwards [radial_surface_supported K,surface_covector_norm_one K.region K.inside] with z hz hn
  unfold boundaryTest
  rw [norm_mul]
  apply mul_le_mul (hM _ (mem_image_of_mem φ (frontier_subset_closure hz))) _ (norm_nonneg _) ((norm_nonneg _).trans (hM _ (mem_image_of_mem φ (frontier_subset_closure hz))))
  have H := (outwardCovector K.region K.center z).le_opNorm (EuclideanSpace.single i (1:ℝ))
  rwa [hn,one_mul] at H
def boundaryTestLp (K : CenteredRegion dim) (i : Fin dim) (φ : Point dim→ℝ) (hφ : Continuous φ) : TraceL2 K :=
  (boundary_test_memLp K i hφ).toLp (boundaryTest K i φ)

theorem smooth_H1_green_boundary (K : CenteredRegion dim) (hd : 0<dim) (i : Fin dim)
    {f φ : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ) :
    bulkPair K.region φ hφ.continuous (partialMap K.region.carrier i (H1SmoothValue K.region f hf).val)+
    bulkPair K.region (bulkPartial i φ) (partial_continuous hφ i) (H1Mass K.region (H1SmoothValue K.region f hf))=
    ⟪boundaryTestLp K i φ hφ.continuous,H1Trace K (H1SmoothValue K.region f hf)⟫_ℝ := by
  let g := f*φ
  have hg : ContDiff ℝ 1 g := hf.mul hφ
  have hgC : HasCompactSupport g := hC.mul_left
  obtain ⟨C,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgC hg (by norm_num)
  let e := EuclideanSpace.single i (1:ℝ)
  have hDer : Integrable (fun x=>lineDeriv ℝ g x e) := by
    have H : (fun x=>lineDeriv ℝ g x e)=fun x=>fderiv ℝ g x e := funext fun x=>
      (hg.differentiable (by norm_num) x).lineDeriv_eq_fderiv
    rw [H]
    exact ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hgC.fderiv_apply ℝ e)
  have H := radial_surface_green_literal K.region K.inside hd e hLip hgC hDer
  have hG (x : Point dim) : lineDeriv ℝ g x e=φ x*bulkPartial i f x+bulkPartial i φ x*f x := by
    rw [(hg.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    have h := ((hf.differentiable (by norm_num) x).hasFDerivAt.mul (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ g x=_ at h
    rw [h]
    simp only [bulkPartial,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul, e]
    ring
  simp_rw [hG] at H
  have h1 : Integrable (fun x=>φ x*bulkPartial i f x) (BulkMeasure K.region.carrier) :=
    ((cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hφ.continuous).integrable_mul
      (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet (partial_continuous hf i)))
  have h2 : Integrable (fun x=>bulkPartial i φ x*f x) (BulkMeasure K.region.carrier) :=
    ((cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet (partial_continuous hφ i)).integrable_mul
      (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hf.continuous))
  rw [integral_add h1 h2] at H
  change bulkPair K.region _ _ (partialMap K.region.carrier i (regionJet K.region f hf))+
    bulkPair K.region _ _ (massMap K.region.carrier (regionJet K.region f hf))=_
  rw [regionJet_partial,regionJet_mass,bulk_pair_actual,bulk_pair_actual]
  rw [H,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(boundary_test_memLp K i hφ.continuous).coeFn_toLp,H1_smooth_trace_ae K f hf] with x hx hy
  change _ = ⟪boundaryTestLp K i φ hφ.continuous x,H1Trace K (H1SmoothValue K.region f hf) x⟫_ℝ
  change boundaryTestLp K i φ hφ.continuous x=boundaryTest K i φ x at hx
  rw [hx,hy]
  change outwardCovector K.region K.center x e*(f x*φ x)=(f x)*(φ x*outwardCovector K.region K.center x e)
  ring
#print axioms boundary_test_memLp
#print axioms smooth_H1_green_boundary
end RobinFull
