import RobinAlignedEndpointSurface
import RobinAlignedTrimTraceBound
import RobinLpAbsCauchy
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_trace_deficit_bound (K : DiameterAlignedBody) (u : TraceL2 (alignedRobinCentered K))
    {g : ℝ→ℝ} (hg : Continuous g) {a : ℝ} (ha : 0<a)
    (hs : ∀ x∉Ioo a (1-a),g x=0) :
    |∫ z,(1-|alignedNy K z|)*g (euclideanX z)*u z ∂alignedSurface K|≤
      (alignedThickness K/a)^2*Real.sqrt ((2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2))*‖u‖ := by
  let σ:=alignedSurface K
  have hG : MemLp (fun z=>g (euclideanX z)) 2 σ:=surface_cont_memLp (alignedRobinCentered K) (hg.comp euclideanX_lipschitz.continuous)
  let G:=hG.toLp (fun z=>g (euclideanX z))
  have hGN : ‖G‖≤Real.sqrt ((2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2)) := by
    have H:=aligned_trim_surface_upper K hg ha hs
    change (∫ z,g (euclideanX z)^2 ∂σ)≤_ at H
    rw [←real_memLp_norm_sq_integral hG] at H
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans H)).mpr H
  have hU : Integrable (fun z=>G z*u z) σ:=(Lp.memLp G).integrable_mul (Lp.memLp u)
  have hI : Integrable (fun z=>(1-|alignedNy K z|)*g (euclideanX z)*u z) σ := by
    have hI' : Integrable (fun z=>(1-|alignedNy K z|)*(G z*u z)) σ := by
      apply hU.bdd_mul' (c:=1) (measurable_const.sub (continuous_abs.measurable.comp (aligned_Ny_measurable K))).aestronglyMeasurable
      filter_upwards [aligned_Ny_abs_le K] with z hz
      change abs (1 - abs (alignedNy K z))≤1
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      linarith [abs_nonneg (alignedNy K z)]
    apply hI'.congr
    filter_upwards [hG.coeFn_toLp] with z hz
    change G z=g (euclideanX z) at hz
    rw [hz];ring
  change ‖∫ z,(1-|alignedNy K z|)*g (euclideanX z)*u z ∂σ‖≤_
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ z,‖(1-|alignedNy K z|)*g (euclideanX z)*u z‖ ∂σ)≤
        (∫ z,(alignedThickness K/a)^2*|G z*u z| ∂σ) := by
      apply integral_mono_ae hI.norm (hU.norm.const_mul _)
      filter_upwards [aligned_normal_trim_deficit K ha,aligned_Ny_abs_le K,hG.coeFn_toLp] with z hD hB hz
      change G z=g (euclideanX z) at hz
      rw [hz,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hB)]
      simp only [Real.norm_eq_abs,abs_mul]
      by_cases h : euclideanX z∈Ioo a (1-a)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hD h) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · simp [hs _ h]
    _ ≤ (alignedThickness K/a)^2*(‖G‖*‖u‖) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (lp_abs_cauchy σ G u) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGN (norm_nonneg _)) (sq_nonneg _)
#print axioms aligned_trace_deficit_bound
end RobinFull
