import VBPeriodicBounds
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

variable {v : ℝ→ℝ} (hs : ContDiff ℝ ∞ v) (hp : ∀ x,0<v x) (hper : Periodic v turn)

theorem vb_aut_shift_bound {C : ℝ} (hC : ∀ x,|v x|≤C) (t x : ℝ) :
    |vbAutFlow hs hp hper t x-x|≤C*|t| := by
  have H := vb_real_lipschitz_bound
    (f:=fun r=>vbAutFlow hs hp hper r x)
    (fun r=>(vb_aut_time hs hp hper r x).differentiableAt)
    (fun r=>by rw [(vb_aut_time hs hp hper r x).deriv]; exact hC _) 0 t
  simpa [vb_aut_zero hs hp hper] using H

theorem vb_aut_value_error {C : ℝ} (hC : 0≤C) (h₀ : ∀ x,|v x|≤C) (h₁ : ∀ x,|deriv v x|≤C)
    {t : ℝ} (ht : 0≤t) (x : ℝ) :
    |vbAutFlow hs hp hper t x-(x+t*v x)|≤C^2*t^2 := by
  let F (r : ℝ) := vbAutFlow hs hp hper r x-(x+r*v x)
  have hD (r : ℝ) : HasDerivAt F (v (vbAutFlow hs hp hper r x)-v x) r :=
    (vb_aut_time hs hp hper r x).sub (by simpa using (((hasDerivAt_id r).mul_const (v x)).const_add x))
  have hB (r : ℝ) (hr : r∈Icc (0:ℝ) t) : |deriv F r|≤C^2*t := by
    rw [(hD r).deriv]
    have H := vb_real_lipschitz_bound (hs.differentiable (by simp)) h₁ x (vbAutFlow hs hp hper r x)
    have H' := vb_aut_shift_bound hs hp hper h₀ r x
    rw [abs_of_nonneg hr.1] at H'
    calc
      _ ≤ C*|vbAutFlow hs hp hper r x-x| := H
      _ ≤ C*(C*r) := mul_le_mul_of_nonneg_left H' hC
      _ ≤ _ := by rw [←mul_assoc,←pow_two]; exact mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=F) (s:=Icc (0:ℝ) t) (x:=0) (y:=t) (fun r _=>(hD r).differentiableAt) hB (convex_Icc _ _) (by simp [ht]) (by simp [ht])
  have hF0 : F 0=0 := by simp [F,vb_aut_zero hs hp hper]
  rw [hF0,sub_zero,sub_zero,Real.norm_of_nonneg ht] at H
  change |F t|≤_
  exact H.trans_eq (by ring)

theorem vb_aut_J_time (t x : ℝ) :
    HasDerivAt (fun r=>deriv (vbAutFlow hs hp hper r) x)
      (deriv v (vbAutFlow hs hp hper t x)*v (vbAutFlow hs hp hper t x)/v x) t := by
  simp_rw [(vb_aut_space hs hp hper _ x).deriv]
  exact (((hs.differentiable (by simp) _).hasDerivAt.comp t (vb_aut_time hs hp hper t x)).div_const _)

theorem vb_aut_derivative_error {m C : ℝ} (hm : 0<m) (hC : 0≤C)
    (hmin : ∀ x,m≤v x) (h₀ : ∀ x,|v x|≤C) (h₁ : ∀ x,|deriv v x|≤C) (h₂ : ∀ x,|deriv (deriv v) x|≤C)
    {t : ℝ} (ht : 0≤t) (x : ℝ) :
    |deriv (vbAutFlow hs hp hper t) x-(1+t*deriv v x)|≤(2*C^3/m)*t^2 := by
  let F (r : ℝ) := deriv (vbAutFlow hs hp hper r) x-(1+r*deriv v x)
  have hD (r : ℝ) : HasDerivAt F
      (deriv v (vbAutFlow hs hp hper r x)*v (vbAutFlow hs hp hper r x)/v x-deriv v x) r :=
    (vb_aut_J_time hs hp hper r x).sub (by simpa using (((hasDerivAt_id r).mul_const (deriv v x)).const_add 1))
  have hB (r : ℝ) (hr : r∈Icc (0:ℝ) t) : |deriv F r|≤(2*C^3/m)*t := by
    rw [(hD r).deriv]
    let y := vbAutFlow hs hp hper r x
    have Hy : |y-x|≤C*r := by simpa [y,abs_of_nonneg hr.1] using vb_aut_shift_bound hs hp hper h₀ r x
    have H1 := (vb_real_lipschitz_bound (hs.differentiable (by simp)) h₁ x y).trans (mul_le_mul_of_nonneg_left Hy hC)
    have H2 := (vb_real_lipschitz_bound ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp)) h₂ x y).trans (mul_le_mul_of_nonneg_left Hy hC)
    have he : deriv v y*v y/v x-deriv v x =
        ((deriv v y-deriv v x)*v y+deriv v x*(v y-v x))/v x := by field_simp [(hp x).ne']; ring
    change |deriv v y*v y/v x-deriv v x|≤_
    rw [he,abs_div,abs_of_pos (hp x)]
    have Hn : |(deriv v y-deriv v x)*v y+deriv v x*(v y-v x)|≤2*C^3*r := by
      apply (abs_add_le _ _).trans
      simp only [abs_mul]
      have A := mul_le_mul H2 (h₀ y) (abs_nonneg _) (mul_nonneg hC (mul_nonneg hC hr.1))
      have B := mul_le_mul (h₁ x) H1 (abs_nonneg _) hC
      nlinarith only [A,B]
    have H := div_le_div_of_nonneg_right Hn (hp x).le
    apply H.trans
    calc
      _ ≤ (2*C^3*r)/m := by
        rw [div_eq_mul_inv,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hp x) hm).2 (hmin x)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC 3)) hr.1)
      _ ≤ _ := by rw [show 2*C^3*r/m=(2*C^3/m)*r by ring]; exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=F) (s:=Icc (0:ℝ) t) (x:=0) (y:=t) (fun r _=>(hD r).differentiableAt) hB (convex_Icc _ _) (by simp [ht]) (by simp [ht])
  have hF0 : F 0=0 := by
    unfold F
    rw [(vb_aut_space hs hp hper 0 x).deriv,vb_aut_zero,div_self (hp x).ne']
    ring
  rw [hF0,sub_zero,sub_zero,Real.norm_of_nonneg ht] at H
  change |F t|≤_
  exact H.trans_eq (by ring)

#print axioms vb_aut_value_error
#print axioms vb_aut_derivative_error
end VirasoroFull
