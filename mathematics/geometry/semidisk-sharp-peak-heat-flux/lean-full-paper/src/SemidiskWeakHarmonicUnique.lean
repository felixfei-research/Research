import SemidiskSmoothHarmonicUnique
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff
namespace SemidiskPhysical

theorem mollify_lipschitz_error {f:Point→ℝ} {C:NNReal} (hf:LipschitzWith C f)
    {ε:ℝ} (hε:0<ε) (x:Point) :
    |mollify ε hε f x-f x|≤(C:ℝ)*ε := by
  let k:=mollKernel ε hε
  have hK:Integrable k:=(mollBump ε hε).integrable_normed
  have hF:Integrable (fun y=>k y*f (x-y)) := mollify_integrand ε hε f hf.continuous.locallyIntegrable x
  have hFx:Integrable (fun y=>k y*f x):=hK.mul_const _
  have hsub:mollify ε hε f x-f x=∫ y,k y*(f (x-y)-f x) := by
    rw [mollify_flip]
    simp_rw [mul_sub]
    rw [integral_sub hF hFx,integral_mul_const,mollKernel_integral ε hε,one_mul]
    rfl
  rw [hsub]
  have hnorm:|∫ y,k y*(f (x-y)-f x)|≤∫ y,|k y*(f (x-y)-f x)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y:Point=>k y*(f (x-y)-f x))
  apply hnorm.trans
  have hh:Integrable (fun y=>|k y*(f (x-y)-f x)|) := by
    have H:Integrable (fun y=>k y*(f (x-y)-f x)) := by simp_rw [mul_sub];exact hF.sub hFx
    exact H.abs
  have HB : (∫ y,|k y*(f (x-y)-f x)|)≤∫ y,k y*((C:ℝ)*ε) := by
    apply integral_mono hh (hK.mul_const _)
    intro y
    by_cases hy:k y=0
    · simp [hy]
    · have hs:‖y‖<ε := by
        have hh:=mollKernel_support ε hε hy
        rw [mem_ball,dist_zero_right] at hh;exact hh
      have hD:dist (x-y) x=‖y‖:=by rw [dist_eq_norm,show x-y-x= -y by abel,norm_neg]
      have H:=hf.dist_le_mul (x-y) x
      rw [Real.dist_eq,hD] at H
      change |k y * (f (x-y)-f x)|≤k y*((C:ℝ)*ε)
      rw [abs_mul,abs_of_nonneg (mollKernel_nonneg ε hε y)]
      exact mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hs.le C.coe_nonneg))
        (mollKernel_nonneg ε hε y)
  exact HB.trans_eq (by rw [integral_mul_const,mollKernel_integral ε hε,one_mul])

theorem weak_harmonic_zero_halfplane {f:Point→ℝ} {C:NNReal} (hf:LipschitzWith C f)
    (hWeak:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫ p,f p*planarLaplacian φ p)=0)
    (hz:∀ p:Point,p.2<0→f p=0) : f=0 := by
  have hM (ε:ℝ) (hε:0<ε):mollify ε hε f=0:=by
    let K:=mollKernel ε hε
    have hK:=mollKernel_smooth ε hε
    have hc:=mollKernel_compact ε hε
    let g:=mollify ε hε f
    have hg:ContDiff ℝ ∞ g:=smoothConvolution_smooth hK hc hf.continuous.locallyIntegrable
    refine smooth_harmonic_zero_halfplane hg ?_ (-ε) ?_
    · intro x
      change planarLaplacian (smoothConvolution K f) x=0
      rw [smoothConvolution_lap hK hc hf.continuous.locallyIntegrable]
      have H:=hWeak (fun y=>K (x-y)) (reflect_test_smooth hK x) (reflect_test_support hc x)
      have hE:(fun p=>planarLaplacian (fun y=>K (x-y)) p)=(fun p=>planarLaplacian K (x-p)):=funext (reflect_test_lap hK x)
      simp_rw [hE] at H
      exact H
    · intro x hx
      rw [mollify_flip]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      by_cases hy:K y=0
      · change K y*f (x-y)=0; rw [hy,zero_mul]
      · have hs:‖y‖<ε:=by
          have hh:=mollKernel_support ε hε hy
          rw [mem_ball,dist_zero_right] at hh;exact hh
        have h2:|y.2|≤‖y‖:=le_max_right _ _
        have he:(x-y).2<0:=by change x.2-y.2<0; linarith [neg_abs_le y.2]
        change K y*f (x-y)=0; rw [hz _ he,mul_zero]
  funext x
  by_contra hx
  have hpos : 0 < |f x| := abs_pos.mpr hx
  let ε:=|f x|/(2*((C:ℝ)+1))
  have hε:0<ε:=by dsimp [ε];positivity
  have H:=mollify_lipschitz_error hf hε x
  rw [hM ε hε] at H
  simp only [Pi.zero_apply,zero_sub,abs_neg] at H
  have hden:0<2*((C:ℝ)+1):=by positivity
  have H': |f x| * (2*((C:ℝ)+1)) ≤ (C:ℝ) * |f x| := by
    apply (le_div_iff₀ hden).1
    simpa [ε,mul_div_assoc] using H
  nlinarith [C.coe_nonneg,mul_nonneg C.coe_nonneg hpos.le]

#print axioms mollify_lipschitz_error
#print axioms weak_harmonic_zero_halfplane
end SemidiskPhysical
