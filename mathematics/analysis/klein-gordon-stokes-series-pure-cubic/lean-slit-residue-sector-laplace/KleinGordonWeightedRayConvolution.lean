import KleinGordonSlitResidueExpansion

open scoped ENNReal NNReal
open Set MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

noncomputable def rayGrowthWeight (ν t : ℝ) : ℝ := Real.exp (ν*t)/(1+ν*t)^2

/-- A weighted convolution estimate with an arbitrarily small constant.
Unlike plain exponential pointwise bounds, the integrable polynomial
factor absorbs every convolution without a growing time factor. -/
theorem rayGrowthWeight_convolution (ν : ℝ) (hν : 0<ν) (t : ℝ) (ht : 0≤t) :
    (∫ s in 0..t,rayGrowthWeight ν s*rayGrowthWeight ν (t-s))≤(4/ν)*rayGrowthWeight ν t := by
  let k : ℝ→ℝ := fun s=>1/(1+ν*s)^2
  have hKpos (s : ℝ) (hs : s∈Icc 0 t) : 0<1+ν*s := by linarith [mul_nonneg hν.le hs.1]
  have hKcontinuous : ContinuousOn k (Icc 0 t) := continuousOn_const.div
    ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
    (fun s hs=>pow_ne_zero _ (hKpos s hs).ne')
  have hkc : ContinuousOn (fun s=>k (t-s)) (Icc 0 t) := hKcontinuous.comp (continuous_const.sub continuous_id).continuousOn (fun s hs=>⟨by linarith [hs.2],by linarith [hs.1]⟩)
  have hwc : ContinuousOn (rayGrowthWeight ν) (Icc 0 t) := by
    unfold rayGrowthWeight
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
      (fun s hs=>pow_ne_zero _ (hKpos s hs).ne')
  have hwt : ContinuousOn (fun s=>rayGrowthWeight ν (t-s)) (Icc 0 t) :=
    hwc.comp (continuous_const.sub continuous_id).continuousOn (fun s hs=>⟨by linarith [hs.2],by linarith [hs.1]⟩)
  have hmono (s : ℝ) (hs : s∈Icc 0 t) :
      rayGrowthWeight ν s*rayGrowthWeight ν (t-s)≤2*rayGrowthWeight ν t*(k s+k (t-s)) := by
    have hx : 0≤ν*s := mul_nonneg hν.le hs.1
    have hy : 0≤ν*(t-s) := mul_nonneg hν.le (sub_nonneg.mpr hs.2)
    have hxy : ν*t=ν*s+ν*(t-s) := by ring
    have hq : (1+ν*t)^2≤2*((1+ν*s)^2+(1+ν*(t-s))^2) := by
      rw [hxy]
      nlinarith [sq_nonneg (ν*s-ν*(t-s))]
    unfold rayGrowthWeight k
    have he : Real.exp (ν*s)*Real.exp (ν*(t-s))=Real.exp (ν*t) := by rw [←Real.exp_add,←hxy]
    have h1 : 0<(1+ν*s)^2 := by positivity
    have h2 : 0<(1+ν*(t-s))^2 := by positivity
    have h3 : 0<(1+ν*t)^2 := by positivity
    have hE : 0<Real.exp (ν*t) := Real.exp_pos _
    rw [div_mul_div_comm,he]
    field_simp [h1.ne',h2.ne',h3.ne']
    nlinarith [mul_le_mul_of_nonneg_left hq hE.le]
  have hki : IntervalIntegrable k volume 0 t := by rw [←uIcc_of_le ht] at hKcontinuous;exact hKcontinuous.intervalIntegrable
  have hkti : IntervalIntegrable (fun s=>k (t-s)) volume 0 t := by rw [←uIcc_of_le ht] at hkc;exact hkc.intervalIntegrable
  have hwi : IntervalIntegrable (fun s=>rayGrowthWeight ν s*rayGrowthWeight ν (t-s)) volume 0 t := by
    have hC := hwc.mul hwt
    rw [←uIcc_of_le ht] at hC
    exact hC.intervalIntegrable
  have hint : (∫ s in 0..t,k s)≤1/ν := by
    let F : ℝ→ℝ := fun s=> -(ν⁻¹)*(1+ν*s)⁻¹
    have hF (s : ℝ) (hs : s∈uIcc 0 t) : HasDerivAt F (k s) s := by
      rw [uIcc_of_le ht] at hs
      have hd := (hasDerivAt_const s (1:ℝ)).add ((hasDerivAt_id s).const_mul ν)
      have hi := hd.inv (hKpos s hs).ne'
      have hf := hi.const_mul (-(ν⁻¹))
      apply hf.congr_deriv
      simp only [zero_add, mul_one,k]
      field_simp [hν.ne', (hKpos s hs).ne']
      rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hki]
    have hFt : F t≤0 := by unfold F; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hν.le)) (inv_nonneg.mpr (hKpos t ⟨ht,le_rfl⟩).le)
    have hF0 : F 0= -(ν⁻¹) := by simp [F]
    rw [hF0,one_div]
    linarith
  calc
    _ ≤ ∫ s in 0..t,2*rayGrowthWeight ν t*(k s+k (t-s)) :=
      intervalIntegral.integral_mono_on ht hwi ((hki.add hkti).const_mul _) hmono
    _ = (2*rayGrowthWeight ν t)*((∫ s in 0..t,k s)+(∫ s in 0..t,k (t-s))) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hki hkti]
    _ = (2*rayGrowthWeight ν t)*((∫ s in 0..t,k s)+(∫ s in 0..t,k s)) := by
      have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) k t
      simpa only [sub_self,sub_zero] using congrArg (fun x=>(2*rayGrowthWeight ν t)*((∫ s in 0..t,k s)+x)) h
    _ ≤ (2*rayGrowthWeight ν t)*(1/ν+1/ν) := mul_le_mul_of_nonneg_left (add_le_add hint hint) (by unfold rayGrowthWeight;positivity)
    _ = _ := by ring

end KGActual
#print axioms KGActual.rayGrowthWeight_convolution
