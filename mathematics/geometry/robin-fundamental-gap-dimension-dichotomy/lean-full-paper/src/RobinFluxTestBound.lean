import RobinBoundedPrimitive
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 1000000
theorem planar_flux_test_bound (K : CenteredRegion 2) {β lam₁ lam₂ : ℝ} {u v : H1 K.region}
    (hu : WeakRobinEigen K β lam₁ u) (hv : WeakRobinEigen K β lam₂ v)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    |∫ x,f x*planarFlux K.region u v x|≤
      |lam₂-lam₁| *(∫ x,|f x|)*(∫ x,|planarOverlap K.region u v x|) := by
  let g := robinPrimitive f
  have hFi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  have hg : ContDiff ℝ 1 g := robin_primitive_C1 hf
  have hgd : deriv g=f := funext fun x=>(robin_primitive_deriv hf.continuous x).deriv
  let A := ∫ x,|f x|
  have hA : 0≤A := integral_nonneg fun _=>abs_nonneg _
  have hgb : ∀ x,|g x|≤A := robin_primitive_bound hFi
  obtain ⟨B,hB,hfb⟩:=continuous_compact_abs_bound hf.continuous hc
  let C := max A B
  have H := planar_slice_weak_flux K hu hv g hg C (hA.trans (le_max_left _ _))
    (fun x=>(hgb x).trans (le_max_left _ _)) (by rw [hgd];exact fun x=>(hfb x).trans (le_max_right _ _))
  rw [hgd] at H
  rw [H,abs_mul]
  have hI : Integrable (fun x=>g x*planarOverlap K.region u v x) :=
    (planar_overlap_integrable K.region u v).bdd_mul hg.continuous.aestronglyMeasurable ⟨A,hgb⟩
  have hD : |∫ x,g x*planarOverlap K.region u v x|≤A*(∫ x,|planarOverlap K.region u v x|) := by
    change ‖∫ x,g x*planarOverlap K.region u v x‖≤_
    apply (norm_integral_le_integral_norm _).trans
    rw [←integral_const_mul]
    apply integral_mono_ae hI.norm ((planar_overlap_integrable K.region u v).norm.const_mul A)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hgb x) (abs_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
#print axioms planar_flux_test_bound
end RobinFull
