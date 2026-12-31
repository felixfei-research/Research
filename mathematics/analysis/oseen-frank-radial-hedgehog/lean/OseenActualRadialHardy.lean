import OseenActualCartesianFlux
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability

theorem awayProduct_cont (f g:V→ℝ) (hf:Continuous f) (h0:nearZero f)
    (hg:∀ x:V,x≠0→ContinuousAt g x) : Continuous (fun x=>f x*g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx:x=0
  · subst x
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [h0] with y hy
    change f y=0 at hy
    simp [hy]
  · exact hf.continuousAt.mul (hg x hx)

theorem awayProduct_integrable (f g:V→ℝ) (hf:Continuous f) (h0:nearZero f)
    (hc:HasCompactSupport f) (hg:∀ x:V,x≠0→ContinuousAt g x) :
    Integrable (fun x=>f x*g x) :=
  (awayProduct_cont f g hf h0 hg).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (f':=g) hc)

theorem nearZero_pd (f:V→ℝ) (h0:nearZero f) (i:Fin 3) : nearZero (pd f i) := by
  filter_upwards [h0.fderiv (𝕜:=ℝ)] with y hy
  unfold pd
  rw [hy]
  simp

theorem radial_cont_at (i:Fin 3) (x:V) (hx:x≠0) :
    ContinuousAt (fun y=>radial y i) x := by
  unfold radial radius
  have h : Continuous (fun y:V=>Real.sqrt (r2 y)) := Real.continuous_sqrt.comp r2_contDiff.continuous
  exact (continuous_apply i).continuousAt.div h.continuousAt (radius_pos x hx).ne'

theorem inverseRadius_cont_at (x:V) (hx:x≠0) :
    ContinuousAt (fun y=>1/radius y) x := by
  have h : Continuous (fun y:V=>radius y) := Real.continuous_sqrt.comp r2_contDiff.continuous
  exact continuousAt_const.div h.continuousAt (radius_pos x hx).ne'

def radialDerivative (f:V→ℝ) (x:V):ℝ := dot (fun i=>pd f i x) (radial x)

theorem radialDerivative_cont (f:V→ℝ) (hf:ContDiff ℝ 1 f) (h0:nearZero f) :
    Continuous (radialDerivative f) := by
  unfold radialDerivative dot
  exact ((awayProduct_cont (pd f 0) (fun y=>radial y 0) (pd_cont f hf 0) (nearZero_pd f h0 0) (radial_cont_at 0)).add
    (awayProduct_cont (pd f 1) (fun y=>radial y 1) (pd_cont f hf 1) (nearZero_pd f h0 1) (radial_cont_at 1))).add
    (awayProduct_cont (pd f 2) (fun y=>radial y 2) (pd_cont f hf 2) (nearZero_pd f h0 2) (radial_cont_at 2))

theorem radialDerivative_support (f:V→ℝ) (hc:HasCompactSupport f) :
    HasCompactSupport (radialDerivative f) := by
  unfold radialDerivative dot
  exact ((HasCompactSupport.mul_right (f':=fun y=>radial y 0) (pd_support f hc 0)).add
    (HasCompactSupport.mul_right (f':=fun y=>radial y 1) (pd_support f hc 1))).add
    (HasCompactSupport.mul_right (f':=fun y=>radial y 2) (pd_support f hc 2))

def radialQuotient (f:V→ℝ) (x:V) := f x/radius x

theorem radialQuotient_cont (f:V→ℝ) (hf:Continuous f) (h0:nearZero f) :
    Continuous (radialQuotient f) := by
  change Continuous (fun x=>f x/radius x)
  simp_rw [div_eq_mul_inv,← one_div]
  exact awayProduct_cont f _ hf h0 inverseRadius_cont_at

theorem radialQuotient_support (f:V→ℝ) (hc:HasCompactSupport f) :
    HasCompactSupport (radialQuotient f) := by
  simpa only [radialQuotient,div_eq_mul_inv] using HasCompactSupport.mul_right (f':=fun x=>(radius x)⁻¹) hc

theorem actual_hardy_cross (f:V→ℝ) (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f) (h0:nearZero f) :
    2*(∫ x,radialDerivative f x*radialQuotient f x)=-(∫ x,(radialQuotient f x)^2) := by
  let F:V→ℝ:=fun x=>f x*f x
  have hF:ContDiff ℝ 1 F:=hf.mul hf
  have hFc:HasCompactSupport F := HasCompactSupport.mul_right (f':=f) hc
  have hF0:nearZero F := by
    filter_upwards [h0] with y hy
    change f y=0 at hy
    simp [F,hy]
  have H:=actual_radial_flux_IBP F hF hFc hF0
  have hp (i:Fin 3) (x:V):pd F i x=2*f x*pd f i x := by
    unfold pd F
    have h:=(hf.differentiable (by norm_num) x).hasFDerivAt
    rw [show fderiv ℝ (fun y=>f y*f y) x = _ from (h.mul h).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul];ring
  have heq (x:V) : dot (fun i=>pd F i x) (weight x)+F x/r2 x =
      2*(radialDerivative f x*radialQuotient f x)+(radialQuotient f x)^2 := by
    simp_rw [hp]
    unfold dot weight F radialDerivative radialQuotient radial r2
    have hr:=radius_sq x
    change radius x^2=(x 0*x 0+x 1*x 1+x 2*x 2) at hr
    simp only [dot]
    rw [←hr]
    simp [div_eq_mul_inv,inv_pow]
    ring
  simp_rw [heq] at H
  have hrd:=radialDerivative_cont f hf h0
  have hrq:=radialQuotient_cont f hf.continuous h0
  have hI : Integrable (fun x=>radialDerivative f x*radialQuotient f x) :=
    (hrd.mul hrq).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=radialQuotient f) (radialDerivative_support f hc))
  have hJ : Integrable (fun x=>(radialQuotient f x)^2) :=
    (hrq.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using HasCompactSupport.mul_right (f':=radialQuotient f) (radialQuotient_support f hc))
  rw [integral_add (hI.const_mul 2) hJ,integral_const_mul] at H
  linarith

theorem actual_radial_hardy (f:V→ℝ) (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f) (h0:nearZero f) :
    (1/4:ℝ)*(∫ x,(radialQuotient f x)^2) ≤ ∫ x,(radialDerivative f x)^2 := by
  have hi:=actual_hardy_cross f hf hc h0
  have hrd:=radialDerivative_cont f hf h0
  have hrq:=radialQuotient_cont f hf.continuous h0
  have hR : Integrable (fun x=>(radialDerivative f x)^2) :=
    (hrd.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using HasCompactSupport.mul_right (f':=radialDerivative f) (radialDerivative_support f hc))
  have hI : Integrable (fun x=>radialDerivative f x*radialQuotient f x) :=
    (hrd.mul hrq).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=radialQuotient f) (radialDerivative_support f hc))
  have hJ : Integrable (fun x=>(radialQuotient f x)^2) :=
    (hrq.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using HasCompactSupport.mul_right (f':=radialQuotient f) (radialQuotient_support f hc))
  have hn : 0≤∫ x,(radialDerivative f x+radialQuotient f x/2)^2 := integral_nonneg (fun x=>sq_nonneg _)
  have he : (fun x=>(radialDerivative f x+radialQuotient f x/2)^2)=
      fun x=>(radialDerivative f x)^2+radialDerivative f x*radialQuotient f x+(1/4:ℝ)*(radialQuotient f x)^2 := by funext x;ring
  rw [he] at hn
  have hh: (∫ x,(radialDerivative f x)^2+radialDerivative f x*radialQuotient f x+(1/4:ℝ)*(radialQuotient f x)^2) =
      (∫ x,(radialDerivative f x)^2)+(∫ x,radialDerivative f x*radialQuotient f x)+(1/4:ℝ)*(∫ x,(radialQuotient f x)^2) := by
    calc
      _ = (∫ x,(radialDerivative f x)^2+radialDerivative f x*radialQuotient f x)+(∫ x,(1/4:ℝ)*(radialQuotient f x)^2) :=
        integral_add (hR.add hI) (hJ.const_mul _)
      _ = _ := by rw [integral_add hR hI,integral_const_mul]
  rw [hh] at hn
  linarith

#print axioms actual_hardy_cross
#print axioms actual_radial_hardy
end OseenStability
