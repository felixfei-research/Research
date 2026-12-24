import LiebActualHarrimanCDFContinuity

/-! Uniform first-coordinate derivative continuity for Harriman phases:
apply the actual whole-line Sobolev supremum estimate to the difference
of marginal roots, then normalize their squares at positive mass. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_Harriman_marginal_uniform_difference
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hD : ∀ n t,HasDerivAt (a n) (da n t) t) (hD0 : ∀ t,HasDerivAt a0 (da0 t) t)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,(da n t-da0 t)^2) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-a0 t|<ε := by
  let B (n : ℕ) := Real.sqrt (2*Real.sqrt (∫ t,(a n t-a0 t)^2)*
    Real.sqrt (∫ t,(da n t-da0 t)^2))
  have hB (n t) : |a n t-a0 t|≤B n := by
    have h := actual_marginal_square_sup_bound (fun t=>a n t-a0 t) (fun t=>da n t-da0 t)
      _ rfl ((ha n).sub ha0) ((hd n).sub hd0) (fun t=>(hD n t).sub (hD0 t)) t
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    simpa only [sq_abs] using h
  have hs1 : Tendsto (fun n=>Real.sqrt (∫ t,(a n t-a0 t)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hS
  have hs2 : Tendsto (fun n=>Real.sqrt (∫ t,(da n t-da0 t)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hSd
  have hs3 : Tendsto (fun n=>2*Real.sqrt (∫ t,(a n t-a0 t)^2)*
    Real.sqrt (∫ t,(da n t-da0 t)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hs1).mul hs2
  have hT : Tendsto B atTop (𝓝 0) := by
    simpa only [B,Function.comp_apply,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hs3
  intro ε hε
  filter_upwards [hT.eventually (Iio_mem_nhds hε)] with n hn t
  exact (hB n t).trans_lt hn

theorem actual_Harriman_marginal_uniform_bound
    (a da : ℝ→ℝ) (ha : MemLp a 2) (hd : MemLp da 2) (hD : ∀ t,HasDerivAt a (da t) t) :
    ∃ M : ℝ,0≤M ∧ ∀ t,|a t|≤M := by
  let M := Real.sqrt (2*Real.sqrt (∫ t,(a t)^2)*Real.sqrt (∫ t,(da t)^2))
  refine ⟨M,Real.sqrt_nonneg _,fun t=>?_⟩
  have h := actual_marginal_square_sup_bound a da _ rfl ha hd hD t
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by simpa only [sq_abs] using h)

theorem actual_Harriman_normalized_square_uniform_limit
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ) (m : ℕ→ℝ) (m0 M : ℝ)
    (hm : ∀ n,0<m n) (hm0 : 0<m0) (hM : 0≤M) (ha0 : ∀ t,|a0 t|≤M)
    (hmT : Tendsto m atTop (𝓝 m0))
    (haT : ∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-a0 t|<ε) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t,|(a n t)^2/m n-(a0 t)^2/m0|<ε := by
  intro ε hε
  let δ := min 1 (ε*m0/(4*(1+2*M)))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos (mul_pos hε hm0) (by positivity))
  have hδ1 : δ≤1 := min_le_left _ _
  have hδ2 : δ≤ε*m0/(4*(1+2*M)) := min_le_right _ _
  have hHalf : ∀ᶠ n in atTop,m0/2<m n := hmT.eventually (Ioi_mem_nhds (by linarith only [hm0]))
  have hInv := hmT.inv₀ hm0.ne'
  have hInvD : Tendsto (fun n=>|(m n)⁻¹-m0⁻¹|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hInv.sub (tendsto_const_nhds (x:=m0⁻¹))).abs
  have hInvSmall : ∀ᶠ n in atTop,|(m n)⁻¹-m0⁻¹|<ε/(2*(1+M^2)) :=
    hInvD.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hHalf,hInvSmall,haT δ hδ] with n hn0 hn1 hn2 t
  have hA : |a n t+a0 t|≤δ+2*M := by
    have he : a n t+a0 t=(a n t-a0 t)+2*a0 t := by ring
    rw [he]
    have h := norm_add_le (a n t-a0 t) (2*a0 t)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,(hn2 t).le,ha0 t]
  have hD : |(a n t)^2-(a0 t)^2|≤δ*(1+2*M) := by
    rw [show (a n t)^2-(a0 t)^2=(a n t-a0 t)*(a n t+a0 t) by ring,abs_mul]
    have h1 : |a n t-a0 t|≤δ := (hn2 t).le
    exact mul_le_mul h1 (hA.trans (by linarith only [hδ1])) (abs_nonneg _) hδ.le
  have hD1 : |(a n t)^2-(a0 t)^2|/m n≤ε/2 := by
    have hδ' := (le_div_iff₀ (by positivity : 0<4*(1+2*M))).mp hδ2
    have hp : δ*(1+2*M)≤ε*m0/4 := by linarith only [hδ']
    apply (div_le_iff₀ (hm n)).mpr
    have hMul := mul_le_mul_of_nonneg_left hn0.le hε.le
    nlinarith only [hD,hp,hMul]
  have hMassBound : (a0 t)^2≤M^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (ha0 t)
  have hD2 : (a0 t)^2 * |(m n)⁻¹-m0⁻¹|<ε/2 := by
    have hm' := (lt_div_iff₀ (by positivity : 0<2*(1+M^2))).mp hn1
    have hAbs := abs_nonneg ((m n)⁻¹-m0⁻¹)
    have hBound := mul_le_mul_of_nonneg_right hMassBound hAbs
    nlinarith only [hm',hAbs,hBound]
  have hEq : (a n t)^2/m n-(a0 t)^2/m0=
      ((a n t)^2-(a0 t)^2)/m n+(a0 t)^2*((m n)⁻¹-m0⁻¹) := by ring
  rw [hEq]
  have hTriangle := norm_add_le (((a n t)^2-(a0 t)^2)/m n) ((a0 t)^2*((m n)⁻¹-m0⁻¹))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_nonneg (hm n).le,
    abs_mul ((a0 t)^2),abs_of_nonneg (sq_nonneg (a0 t))] at hTriangle
  linarith only [hTriangle,hD1,hD2]

theorem actual_Harriman_CDF_derivative_uniform_continuity
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hD : ∀ n t,HasDerivAt (a n) (da n t) t) (hD0 : ∀ t,HasDerivAt a0 (da0 t) t)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,(da n t-da0 t)^2) atTop (𝓝 0))
    (m : ℕ→ℝ) (m0 : ℝ) (hm : ∀ n,0<m n) (hm0 : 0<m0)
    (hMass : ∀ n,(∫ t,(a n t)^2)=m n) (hMass0 : (∫ t,(a0 t)^2)=m0) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t,|(a n t)^2/m n-(a0 t)^2/m0|<ε := by
  obtain ⟨M,hM,hBound⟩ := actual_Harriman_marginal_uniform_bound a0 da0 ha0 hd0 hD0
  have hmT := actual_Harriman_marginal_mass_continuity a a0 ha ha0 hS
  simp_rw [hMass,hMass0] at hmT
  exact actual_Harriman_normalized_square_uniform_limit a a0 m m0 M hm hm0 hM hBound hmT
    (actual_Harriman_marginal_uniform_difference a da a0 da0 ha ha0 hd hd0 hD hD0 hS hSd)

#print axioms actual_Harriman_marginal_uniform_difference
#print axioms actual_Harriman_marginal_uniform_bound
#print axioms actual_Harriman_normalized_square_uniform_limit
#print axioms actual_Harriman_CDF_derivative_uniform_continuity
end
end LiebFiniteSpinSewing
