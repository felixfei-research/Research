import SemidiskCircleDifferential
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected VirasoroDistance
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def circleMean (f:Point→ℝ) (x:Point) (r:ℝ) := (∫ θ in (0:ℝ)..turn,f (circlePoint x r θ))/turn
def circleMeanD (f:Point→ℝ) (x:Point) (r:ℝ) := (∫ θ in (0:ℝ)..turn,fderiv ℝ f (circlePoint x r θ) (circleE θ))/turn
def circleMeanDD (f:Point→ℝ) (x:Point) (r:ℝ) :=
  (∫ θ in (0:ℝ)..turn,secondJet f (circlePoint x r θ) (circleE θ) (circleE θ))/turn

theorem circleE_smooth : ContDiff ℝ ∞ circleE := Real.contDiff_cos.prodMk Real.contDiff_sin
theorem circleF_smooth : ContDiff ℝ ∞ circleF := Real.contDiff_sin.neg.prodMk Real.contDiff_cos
theorem circlePoint_param_smooth (x:Point) : ContDiff ℝ ∞ (fun p:Point=>circlePoint x p.1 p.2) := by
  unfold circlePoint
  exact contDiff_const.add (contDiff_fst.smul (circleE_smooth.comp contDiff_snd))

theorem firstJet_smooth {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f):=hf.fderiv_right (by simp)
theorem secondJet_smooth {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)):=(firstJet_smooth hf).fderiv_right (by simp)

theorem circle_radial_param_smooth {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) :
    ContDiff ℝ ∞ (fun p:Point=>fderiv ℝ f (circlePoint x p.1 p.2) (circleE p.2)) :=
  ((hf.fderiv_right (by simp)).comp (circlePoint_param_smooth x)).clm_apply (circleE_smooth.comp contDiff_snd)

theorem circle_second_param_smooth {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) :
    ContDiff ℝ ∞ (fun p:Point=>secondJet f (circlePoint x p.1 p.2) (circleE p.2) (circleE p.2)) :=
  (((secondJet_smooth hf).comp (circlePoint_param_smooth x)).clm_apply
    (circleE_smooth.comp contDiff_snd)).clm_apply (circleE_smooth.comp contDiff_snd)

theorem circleMean_smooth {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) :
    ContDiff ℝ ∞ (circleMean f x) :=
  (integral_circle_contDiff (hf.comp (circlePoint_param_smooth x))).div_const _

theorem circleMeanD_smooth {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) :
    ContDiff ℝ ∞ (circleMeanD f x) := (integral_circle_contDiff (circle_radial_param_smooth hf x)).div_const _

theorem circleMean_deriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r:ℝ) :
    HasDerivAt (circleMean f x) (circleMeanD f x r) r := by
  let F:Point→ℝ:=fun p=>f (circlePoint x p.1 p.2)
  have hF:ContDiff ℝ ∞ F:=hf.comp (circlePoint_param_smooth x)
  have H: firstPartial F=fun p=>fderiv ℝ f (circlePoint x p.1 p.2) (circleE p.2) := by
    funext p
    exact (firstPartial_hasDerivAt hF p.1 p.2).unique (polar_rDeriv hf x p.1 p.2)
  have h:= (integral_firstPartial_hasDerivAt hF r).div_const turn
  rw [H] at h
  exact h

theorem circleMeanD_deriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r:ℝ) :
    HasDerivAt (circleMeanD f x) (circleMeanDD f x r) r := by
  let F:Point→ℝ:=fun p=>fderiv ℝ f (circlePoint x p.1 p.2) (circleE p.2)
  have hF:ContDiff ℝ ∞ F:=circle_radial_param_smooth hf x
  have H:firstPartial F=fun p=>secondJet f (circlePoint x p.1 p.2) (circleE p.2) (circleE p.2) := by
    funext p
    exact (firstPartial_hasDerivAt hF p.1 p.2).unique (polar_rrDeriv hf x p.1 p.2)
  have h:= (integral_firstPartial_hasDerivAt hF r).div_const turn
  rw [H] at h
  exact h

theorem circleMean_zero (f:Point→ℝ) (x:Point) : circleMean f x 0=f x := by
  unfold circleMean circlePoint turn
  simp [intervalIntegral.integral_const,smul_eq_mul,Real.pi_ne_zero]

theorem angular_tangent_period_integral {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r:ℝ) :
    (∫ θ in (0:ℝ)..turn,r*secondJet f (circlePoint x r θ) (circleF θ) (circleF θ)-
      fderiv ℝ f (circlePoint x r θ) (circleE θ))=0 := by
  let F:ℝ→ℝ:=fun θ=>fderiv ℝ f (circlePoint x r θ) (circleF θ)
  have h (θ:ℝ):HasDerivAt F (r*secondJet f (circlePoint x r θ) (circleF θ) (circleF θ)-
      fderiv ℝ f (circlePoint x r θ) (circleE θ)) θ:=polar_thetaGradientDeriv hf x r θ
  have hc:Continuous (fun θ=>r*secondJet f (circlePoint x r θ) (circleF θ) (circleF θ)-
      fderiv ℝ f (circlePoint x r θ) (circleE θ)) := by
    have hc0:Continuous (circlePoint x r):=by unfold circlePoint;exact continuous_const.add (continuous_const.smul circleE_smooth.continuous)
    have hd:Continuous (fderiv ℝ f):=(firstJet_smooth hf).continuous
    have hdd:Continuous (fderiv ℝ (fderiv ℝ f)):=(secondJet_smooth hf).continuous
    exact (continuous_const.mul (((hdd.comp hc0).clm_apply circleF_smooth.continuous).clm_apply circleF_smooth.continuous)).sub
      ((hd.comp hc0).clm_apply circleE_smooth.continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>h θ) (hc.intervalIntegrable _ _)]
  unfold F circlePoint circleE circleF turn
  rw [Real.cos_two_pi,Real.sin_two_pi,Real.cos_zero,Real.sin_zero,sub_self]

theorem circleMean_lap_identity {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r:ℝ) :
    r*circleMeanDD f x r+circleMeanD f x r=r*circleMean (planarLaplacian f) x r := by
  have h:=angular_tangent_period_integral hf x r
  have hc0:Continuous (circlePoint x r):=by unfold circlePoint;exact continuous_const.add (continuous_const.smul circleE_smooth.continuous)
  have hd:Continuous (fderiv ℝ f):=(firstJet_smooth hf).continuous
  have hdd:Continuous (fderiv ℝ (fderiv ℝ f)):=(secondJet_smooth hf).continuous
  have h1:Continuous (fun θ=>secondJet f (circlePoint x r θ) (circleF θ) (circleF θ)):=
    ((hdd.comp hc0).clm_apply circleF_smooth.continuous).clm_apply circleF_smooth.continuous
  have h2:Continuous (fun θ=>fderiv ℝ f (circlePoint x r θ) (circleE θ)):=
    (hd.comp hc0).clm_apply circleE_smooth.continuous
  have h3:Continuous (fun θ=>secondJet f (circlePoint x r θ) (circleE θ) (circleE θ)):=
    ((hdd.comp hc0).clm_apply circleE_smooth.continuous).clm_apply circleE_smooth.continuous
  rw [intervalIntegral.integral_sub ((continuous_const.mul h1).intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  unfold circleMeanDD circleMeanD circleMean
  have he:(∫ θ in (0:ℝ)..turn,planarLaplacian f (circlePoint x r θ))=
    (∫ θ in (0:ℝ)..turn,secondJet f (circlePoint x r θ) (circleE θ) (circleE θ))+
    (∫ θ in (0:ℝ)..turn,secondJet f (circlePoint x r θ) (circleF θ) (circleF θ)) := by
    rw [←intervalIntegral.integral_add (h3.intervalIntegrable _ _) (h1.intervalIntegrable _ _)]
    congr 1
    funext θ
    rw [lap_secondJet hf,secondJet_rotated]
  rw [he]
  linear_combination -h / turn

#print axioms circleMean_deriv
#print axioms circleMeanD_deriv
#print axioms circleMean_zero
#print axioms circleMean_lap_identity
end SemidiskPhysical
