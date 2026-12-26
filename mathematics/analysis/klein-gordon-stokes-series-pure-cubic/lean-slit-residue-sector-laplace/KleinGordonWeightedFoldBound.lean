import KleinGordonWeightedRayConvolution

open scoped ENNReal NNReal
open Set MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1700000

theorem rayGrowthWeight_nonnegative (ν t : ℝ) : 0≤rayGrowthWeight ν t := by unfold rayGrowthWeight;positivity
theorem rayGrowthWeight_positive (ν t : ℝ) (hν : 0≤ν) (ht : 0≤t) : 0<rayGrowthWeight ν t := by
  unfold rayGrowthWeight
  exact div_pos (Real.exp_pos _) (pow_pos (by linarith [mul_nonneg hν ht]) _)

theorem rayFold_weighted_bound (f : ℝ→Wiener) (hfc : Causal f) (hcont : ContinuousOn f (Ici 0))
    (ν : ℝ) (hν : 0<ν) (B T : ℝ) (hB : 0≤B)
    (hbound : ∀ t∈Icc 0 T,‖f t‖≤B*rayGrowthWeight ν t) (n : ℕ) :
    ∀ t∈Icc 0 T,‖rayFold f (n+1) t‖≤B^(n+1)*(4/ν)^n*rayGrowthWeight ν t := by
  induction n with
  | zero => intro t ht;simpa [rayFold] using hbound t ht
  | succ n ih =>
    intro t ht
    change ‖rayConv f (rayFold f (n+1)) t‖≤_
    rw [rayConv_interval _ _ hfc (rayFold_causal f hfc _) t ht.1]
    have hK (s : ℝ) (hs : s∈Icc 0 t) :
        ‖wienerConvolution (f s) (rayFold f (n+1) (t-s))‖≤
          (B^(n+1+1)*(4/ν)^n)*(rayGrowthWeight ν s*rayGrowthWeight ν (t-s)) := by
      refine (wienerConvolution_norm_le _ _).trans ?_
      have hsT : s∈Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
      have htsT : t-s∈Icc 0 T := ⟨by linarith [hs.2],by linarith [hs.1,ht.2]⟩
      calc
        _ ≤ (B*rayGrowthWeight ν s)*(B^(n+1)*(4/ν)^n*rayGrowthWeight ν (t-s)) :=
          mul_le_mul (hbound s hsT) (ih (t-s) htsT) (norm_nonneg _) (mul_nonneg hB (rayGrowthWeight_nonnegative ν s))
        _ = _ := by rw [pow_succ];ring
    have hwi : IntervalIntegrable (fun s=>rayGrowthWeight ν s*rayGrowthWeight ν (t-s)) volume 0 t := by
      have hc : ContinuousOn (rayGrowthWeight ν) (Icc 0 t) := by
        unfold rayGrowthWeight
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
          (fun s hs=>pow_ne_zero _ (by linarith [mul_nonneg hν.le hs.1]))
      have hsub : Continuous (fun s:ℝ=>t-s) := continuous_const.sub continuous_id
      have hmap : MapsTo (fun s:ℝ=>t-s) (Icc 0 t) (Icc 0 t) := fun s hs=>⟨by linarith [hs.2],by linarith [hs.1]⟩
      have h := hc.mul (hc.comp hsub.continuousOn hmap)
      rw [←uIcc_of_le ht.1] at h
      exact h.intervalIntegrable
    have hi := global_rayFold_integrand_integrable f hfc hcont t (n+1)
    calc
      _ ≤ ∫ s in 0..t,‖wienerConvolution (f s) (rayFold f (n+1) (t-s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in 0..t,(B^(n+1+1)*(4/ν)^n)*(rayGrowthWeight ν s*rayGrowthWeight ν (t-s)) :=
        intervalIntegral.integral_mono_on ht.1 hi.norm.intervalIntegrable (hwi.const_mul _) hK
      _ = (B^(n+1+1)*(4/ν)^n)*(∫ s in 0..t,rayGrowthWeight ν s*rayGrowthWeight ν (t-s)) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (B^(n+1+1)*(4/ν)^n)*((4/ν)*rayGrowthWeight ν t) :=
        mul_le_mul_of_nonneg_left (rayGrowthWeight_convolution ν hν t ht.1) (by positivity)
      _ = _ := by rw [pow_succ (4/ν)];ring

end KGActual
#print axioms KGActual.rayFold_weighted_bound
