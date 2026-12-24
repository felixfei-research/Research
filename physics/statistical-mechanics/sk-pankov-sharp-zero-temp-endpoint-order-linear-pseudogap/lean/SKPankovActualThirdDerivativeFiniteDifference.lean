import SKPankovActualEndpointFromBridgeMomentLaws

/-! Exact third-order forward difference estimate used for the
Gaussian derivative tail: three real mean-value steps and one more
derivative bound, avoiding an assumed Taylor-remainder estimate. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

def actualForwardDiff (h : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ := f (x+h)-f x

theorem actual_forward_diff_hasDeriv (h : ℝ) (f f' : ℝ→ℝ)
    (hD : ∀ x,HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (actualForwardDiff h f) (actualForwardDiff h f' x) x := by
  have hs : HasDerivAt (fun r=>f (r+h)) (f' (x+h)) x := by
    simpa only [Function.comp_def,mul_one] using (hD (x+h)).comp x ((hasDerivAt_id x).add_const h)
  exact hs.sub (hD x)

theorem actual_forward_diff_mean_value (f f' : ℝ→ℝ)
    (x h : ℝ) (hh : 0<h) (hD : ∀ r,HasDerivAt f (f' r) r) :
    ∃ z∈Ioo x (x+h),actualForwardDiff h f x=h*f' z := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f f' (a:=x) (b:=x+h) (by linarith only [hh])
    (fun r _=>(hD r).continuousAt.continuousWithinAt) (fun r _=>hD r)
  have he' : f' z=(f (x+h)-f x)/h := by rw [show x+h-x=h by ring] at he; exact he
  refine ⟨z,hz,?_⟩
  dsimp [actualForwardDiff]
  rw [he']
  field_simp

theorem actual_third_forward_diff_mean_value
    (f f₁ f₂ f₃ : ℝ→ℝ) (x h : ℝ) (hh : 0<h)
    (hD₁ : ∀ r,HasDerivAt f (f₁ r) r)
    (hD₂ : ∀ r,HasDerivAt f₁ (f₂ r) r)
    (hD₃ : ∀ r,HasDerivAt f₂ (f₃ r) r) :
    ∃ z∈Ioo x (x+3*h),
      actualForwardDiff h (actualForwardDiff h (actualForwardDiff h f)) x=h^3*f₃ z := by
  have h₁ := actual_forward_diff_hasDeriv h f f₁ hD₁
  have h₁' := actual_forward_diff_hasDeriv h (actualForwardDiff h f) (actualForwardDiff h f₁) h₁
  have h₂ := actual_forward_diff_hasDeriv h f₁ f₂ hD₂
  obtain ⟨z₁,hz₁,he₁⟩ := actual_forward_diff_mean_value
    (actualForwardDiff h (actualForwardDiff h f)) (actualForwardDiff h (actualForwardDiff h f₁)) x h hh h₁'
  obtain ⟨z₂,hz₂,he₂⟩ := actual_forward_diff_mean_value
    (actualForwardDiff h f₁) (actualForwardDiff h f₂) z₁ h hh h₂
  obtain ⟨z₃,hz₃,he₃⟩ := actual_forward_diff_mean_value f₂ f₃ z₂ h hh hD₃
  refine ⟨z₃,⟨by linarith only [hz₁.1,hz₂.1,hz₃.1],by linarith only [hz₁.2,hz₂.2,hz₃.2]⟩,?_⟩
  rw [he₁,he₂,he₃]
  ring

theorem actual_third_derivative_difference_bound
    (f f₁ f₂ f₃ f₄ : ℝ→ℝ) (x h c M C : ℝ) (hh : 0<h) (hC : 0≤C)
    (hD₁ : ∀ r,HasDerivAt f (f₁ r) r)
    (hD₂ : ∀ r,HasDerivAt f₁ (f₂ r) r)
    (hD₃ : ∀ r,HasDerivAt f₂ (f₃ r) r)
    (hD₄ : ∀ r,HasDerivAt f₃ (f₄ r) r)
    (hLoc : ∀ r∈Icc x (x+3*h),|f r-c|≤M)
    (hF₄ : ∀ r∈Icc x (x+3*h),|f₄ r|≤C) :
    |f₃ x|≤8*M/h^3+3*h*C := by
  let Δ := actualForwardDiff h
  have hΔ₁ (z : ℝ) (hz : z∈Icc x (x+2*h)) : |Δ f z|≤2*M := by
    have h₀ : z∈Icc x (x+3*h) := ⟨hz.1,by linarith only [hz.2,hh]⟩
    have h₁ : z+h∈Icc x (x+3*h) := ⟨by linarith only [hz.1,hh],by linarith only [hz.2]⟩
    have ha := abs_sub (f (z+h)-c) (f z-c)
    change |f (z+h)-f z|≤2*M
    rw [show f (z+h)-f z=(f (z+h)-c)-(f z-c) by ring]
    linarith only [ha,hLoc z h₀,hLoc (z+h) h₁]
  have hΔ₂ (z : ℝ) (hz : z∈Icc x (x+h)) : |Δ (Δ f) z|≤4*M := by
    have h₀ : z∈Icc x (x+2*h) := ⟨hz.1,by linarith only [hz.2,hh]⟩
    have h₁ : z+h∈Icc x (x+2*h) := ⟨by linarith only [hz.1,hh],by linarith only [hz.2]⟩
    have ha := abs_sub (Δ f (z+h)) (Δ f z)
    change |Δ f (z+h)-Δ f z|≤4*M
    linarith only [ha,hΔ₁ z h₀,hΔ₁ (z+h) h₁]
  have hΔ₃ : |Δ (Δ (Δ f)) x|≤8*M := by
    have h₀ : x∈Icc x (x+h) := ⟨le_rfl,by linarith only [hh]⟩
    have h₁ : x+h∈Icc x (x+h) := ⟨by linarith only [hh],le_rfl⟩
    have ha := abs_sub (Δ (Δ f) (x+h)) (Δ (Δ f) x)
    change |Δ (Δ f) (x+h)-Δ (Δ f) x|≤8*M
    linarith only [ha,hΔ₂ x h₀,hΔ₂ (x+h) h₁]
  obtain ⟨z,hz,hEq⟩ := actual_third_forward_diff_mean_value f f₁ f₂ f₃ x h hh hD₁ hD₂ hD₃
  change Δ (Δ (Δ f)) x=h^3*f₃ z at hEq
  rw [hEq,abs_mul,abs_of_nonneg (pow_pos hh 3).le] at hΔ₃
  have hZ : |f₃ z|≤8*M/h^3 := (le_div_iff₀ (pow_pos hh 3)).mpr (by linarith only [hΔ₃])
  obtain ⟨w,hw,hMVT⟩ := exists_hasDerivAt_eq_slope f₃ f₄ hz.1
    (fun y _=>(hD₄ y).continuousAt.continuousWithinAt) (fun y _=>hD₄ y)
  have hwe : w∈Icc x (x+3*h) := ⟨hw.1.le,hw.2.le.trans hz.2.le⟩
  have hB : |f₃ x-f₃ z|≤3*h*C := by
    have he : f₃ z-f₃ x=(z-x)*f₄ w := by
      rw [hMVT]; field_simp [sub_ne_zero.mpr hz.1.ne']
    rw [abs_sub_comm,he,abs_mul,abs_of_pos (sub_pos.mpr hz.1)]
    calc
      _ ≤ (z-x)*C := mul_le_mul_of_nonneg_left (hF₄ w hwe) (sub_nonneg.mpr hz.1.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hz.2]) hC
  have h := abs_add_le (f₃ x-f₃ z) (f₃ z)
  rw [sub_add_cancel] at h
  linarith only [h,hB,hZ]

#print axioms actual_forward_diff_hasDeriv
#print axioms actual_forward_diff_mean_value
#print axioms actual_third_forward_diff_mean_value
#print axioms actual_third_derivative_difference_bound

end
end SKPankov
