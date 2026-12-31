import SemidiskRadialKernel
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel VirasoroDistance EndoJordan EndoConnected
open scoped Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000

def radialMass (R:ℝ):ℝ := ∫ z,radialKernel R z
def radialFactor (k R:ℝ):ℝ := ∫ r in Ioo (0:ℝ) R,r*radialWeight R r*(turn*scaledJ0 k r)

theorem radialMass_pos {R:ℝ} (hR:0<R) : 0<radialMass R := by
  have hI:Integrable (radialKernel R) :=
    (radialKernel_smooth R).continuous.integrable_of_hasCompactSupport (radialKernel_compact hR)
  apply (integral_pos_iff_support_of_nonneg (radialKernel_nonneg R) hI).mpr
  have hO:IsOpen (Function.support (radialKernel R)) := (radialKernel_smooth R).continuous.isOpen_support
  have hn:(Function.support (radialKernel R)).Nonempty := by
    refine ⟨0,?_⟩
    change radialKernel R (0:Point)≠0
    unfold radialKernel
    simp [Real.smoothTransition.one_of_one_le]
  exact hO.measure_pos volume hn

theorem radialMass_formula {R:ℝ} (hR:0<R) :
    radialMass R=∫ r in Ioo (0:ℝ) R,r*radialWeight R r*turn := by
  have H:=radial_kernel_formula (f:=fun _ :Point=>1) continuous_const hR 0
  have he:smoothConvolution (radialKernel R) (fun _ :Point=>1) 0=radialMass R := by
    rw [radial_kernel_shift]
    simp [radialMass]
  rw [he] at H
  have hM(r:ℝ):circleMean (fun _ :Point=>1) 0 r=1 := by unfold circleMean turn;simp [intervalIntegral.integral_const,smul_eq_mul,Real.pi_ne_zero]
  simpa [hM] using H

theorem radialFactor_lower {k R:ℝ} (hk:0≤k) (hR:0<R) (hs:k*R≤1) :
    radialMass R/2≤radialFactor k R := by
  rw [radialMass_formula hR,←integral_div]
  unfold radialFactor
  have hW:Continuous (radialWeight R):=by unfold radialWeight;fun_prop
  have hJ:Continuous (scaledJ0 k):=j0_smooth.continuous.comp (continuous_const.mul continuous_id)
  have hT:0<turn:=by unfold turn;positivity
  apply setIntegral_mono_on
  · exact (((continuous_id.mul hW).mul continuous_const).div_const 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  · exact ((continuous_id.mul hW).mul (continuous_const.mul hJ)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro r hr
    have H:|k*r|≤1:=by rw [abs_of_nonneg (mul_nonneg hk hr.1.le)];exact (mul_le_mul_of_nonneg_left hr.2.le hk).trans hs
    have h:=j0_small_lower H
    change 1/2≤scaledJ0 k r at h
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤r*radialWeight R r*turn from mul_nonneg (mul_nonneg hr.1.le (radialWeight_nonneg R r)) hT.le)]

theorem radialFactor_pos {k R:ℝ} (hk:0≤k) (hR:0<R) (hs:k*R≤1) : 0<radialFactor k R :=
  (half_pos (radialMass_pos hR)).trans_le (radialFactor_lower hk hR hs)

theorem radial_readout_lower {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) {k R:ℝ}
    (hk:0≤k) (hR:0<R) (hs:k*R≤1)
    (hP:∀ r∈Icc (0:ℝ) R,∀ θ,0≤planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ)) :
    radialFactor k R*f x≤smoothConvolution (radialKernel R) f x := by
  rw [radial_kernel_formula hf.continuous hR,radialFactor,←integral_mul_const]
  have hW:Continuous (radialWeight R):=by unfold radialWeight;fun_prop
  have hJ:Continuous (scaledJ0 k):=j0_smooth.continuous.comp (continuous_const.mul continuous_id)
  have hT:0<turn:=by unfold turn;positivity
  apply setIntegral_mono_on
  · exact ((((continuous_id.mul hW).mul (continuous_const.mul hJ)).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · exact (((continuous_id.mul hW).mul (continuous_const.mul (circleMean_smooth hf x).continuous)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro r hr
    have h:=circleMean_lower hf x hk hR hs hP r (Ioo_subset_Icc_self hr)
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤r*radialWeight R r*turn from mul_nonneg (mul_nonneg hr.1.le (radialWeight_nonneg R r)) hT.le)]

theorem radial_readout_exact {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) {k R:ℝ}
    (hk:0≤k) (hR:0<R) (hs:k*R≤1)
    (hP:∀ r∈Icc (0:ℝ) R,∀ θ,planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ)=0) :
    radialFactor k R*f x=smoothConvolution (radialKernel R) f x := by
  rw [radial_kernel_formula hf.continuous hR,radialFactor,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  change r*radialWeight R r*(turn*scaledJ0 k r)*f x=r*radialWeight R r*(turn*circleMean f x r)
  rw [←circleMean_exact hf x hk hR hs hP r (Ioo_subset_Icc_self hr)]
  ring

#print axioms radialFactor_pos
#print axioms radial_readout_lower
#print axioms radial_readout_exact
end SemidiskPhysical
