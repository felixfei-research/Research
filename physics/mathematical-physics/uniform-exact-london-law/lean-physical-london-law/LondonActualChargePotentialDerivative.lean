import LondonActualCoulombLocalConvolution

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- The actual potential of a bounded compactly supported C¹ charge
density is differentiable, by shifting the locally integrable
singularity onto the smooth density. The gradient is its literal
vector Coulomb convolution, not an assumed source derivative. -/
theorem actual_london_charge_potential_derivative
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(grad:E→E)
    (hρ:Continuous ρ)(hGrad:Continuous grad)
    (hDeriv:∀x,HasFDerivAt ρ (innerSL ℝ (grad x)) x)
    {B C R:ℝ}(hC:0≤C)(hBound:∀v,‖ρ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,R≤‖v‖→ρ v=0)(hGSupp:∀v,R≤‖v‖→grad v=0)(x:E):
    HasFDerivAt (londonChargePotential μ ρ)
      (innerSL ℝ (londonShiftedCoulomb μ grad x)) x:=by
  let F:=fun u z:E=>londonCoulombKernel 0 z • ρ (u+z)
  let F':=fun z:E=>londonCoulombKernel 0 z • innerSL ℝ (grad (x+z))
  let S:=closedBall (0:E) (R+‖x‖+2)
  let bd:=fun z:E=>C*(S.indicator (londonCoulombKernel 0) z)
  have hL:LipschitzWith (⟨C,hC⟩:NNReal) ρ:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (fun v=>(hDeriv v).differentiableAt)
    intro v
    rw [show fderiv ℝ ρ v=innerSL ℝ (grad v) from (hDeriv v).fderiv]
    exact_mod_cast (show ‖innerSL ℝ (grad v)‖≤C by rw [innerSL_apply_norm];exact hGBound v)
  have hFm:∀ᶠ u in 𝓝 x,AEStronglyMeasurable (F u) μ:=Eventually.of_forall (fun u=>
    ((actual_london_coulomb_kernel_measurable (0:E)).smul
      (hρ.comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable)
  have hFi:Integrable (F x) μ:=actual_london_shifted_coulomb_integrable μ hDim ρ hρ hBound hSupp x
  have hGi:Integrable (fun z=>londonCoulombKernel 0 z • grad (x+z)) μ:=
    actual_london_shifted_coulomb_integrable μ hDim grad hGrad hGBound hGSupp x
  have hEqF':F'=(fun z=>innerSL ℝ (londonCoulombKernel 0 z • grad (x+z))):=by
    funext z
    exact (map_smul (innerSL ℝ) _ _).symm
  have hF'i:Integrable F' μ:=by
    rw [hEqF']
    exact (innerSL ℝ).integrable_comp hGi
  have hbd:Integrable bd μ:=(actual_london_coulomb_ball_integrable μ hDim _).const_mul C
  have hb0(z:E):0≤bd z:=mul_nonneg hC (indicator_nonneg (fun a _=>actual_london_coulomb_kernel_nonneg 0 a) z)
  have hLip:∀ᵐ z ∂μ,LipschitzOnWith (Real.nnabs (bd z)) (F · z) (ball x 1):=by
    apply Eventually.of_forall
    intro z
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [Real.coe_nnabs,abs_of_nonneg (hb0 z)]
    by_cases hz:z∈S
    · unfold bd
      rw [indicator_of_mem hz]
      have hK:0≤londonCoulombKernel (0:E) z:=actual_london_coulomb_kernel_nonneg _ _
      have H:=hL.dist_le_mul (u+z) (v+z)
      rw [dist_add_right] at H
      change dist (londonCoulombKernel 0 z*ρ (u+z)) (londonCoulombKernel 0 z*ρ (v+z))≤_
      rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg hK]
      have H':|ρ (u+z)-ρ (v+z)|≤C*dist u v:=by simpa only [Real.dist_eq] using H
      exact (mul_le_mul_of_nonneg_left H' hK).trans_eq (by ring)
    · have hu0: F u z=0:=by
        have H:=actual_london_shifted_kernel_dom ρ hBound hSupp x u z hu
        rw [indicator_of_notMem hz,mul_zero] at H
        exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
      have hv0:F v z=0:=by
        have H:=actual_london_shifted_kernel_dom ρ hBound hSupp x v z hv
        rw [indicator_of_notMem hz,mul_zero] at H
        exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
      change dist (F u z) (F v z)≤bd z*dist u v
      rw [hu0,hv0,dist_self]
      exact mul_nonneg (hb0 z) dist_nonneg
  have hDiff:∀ᵐ z ∂μ,HasFDerivAt (F · z) (F' z) x:=by
    apply Eventually.of_forall
    intro z
    have H:HasFDerivAt (fun u:E=>ρ (u+z)) (innerSL ℝ (grad (x+z))) x:=by
      simpa only [ContinuousLinearMap.comp_id] using (hDeriv (x+z)).comp x ((hasFDerivAt_id x).add_const z)
    exact H.const_smul (londonCoulombKernel (0:E) z)
  have D:HasFDerivAt (fun u=>∫z,F u z ∂μ) (∫z,F' z ∂μ) x:=
    (hasFDerivAt_integral_of_dominated_loc_of_lip (by norm_num:0<(1:ℝ)) hFm hFi hF'i.aestronglyMeasurable hLip hbd hDiff).2
  have hFE:(fun u=>∫z,F u z ∂μ)=londonChargePotential μ ρ:=by
    funext u
    exact (actual_london_charge_potential_shift μ ρ u).symm
  have hDE:(∫z,F' z ∂μ)=innerSL ℝ (londonShiftedCoulomb μ grad x):=by
    rw [hEqF',ContinuousLinearMap.integral_comp_comm _ hGi]
    rfl
  rwa [hFE,hDE] at D

theorem actual_london_charge_potential_continuity_gradient
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(grad:E→E)
    (hρ:Continuous ρ)(hGrad:Continuous grad)
    (hDeriv:∀x,HasFDerivAt ρ (innerSL ℝ (grad x)) x)
    {B C R:ℝ}(hC:0≤C)(hBound:∀v,‖ρ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,R≤‖v‖→ρ v=0)(hGSupp:∀v,R≤‖v‖→grad v=0):
    Continuous (londonChargePotential μ ρ) ∧ Continuous (londonShiftedCoulomb μ grad) ∧
      ∀x,HasFDerivAt (londonChargePotential μ ρ) (innerSL ℝ (londonShiftedCoulomb μ grad x)) x:=by
  have D(x:E):=actual_london_charge_potential_derivative μ hDim ρ grad hρ hGrad hDeriv hC hBound hGBound hSupp hGSupp x
  exact ⟨continuous_iff_continuousAt.mpr (fun x=>(D x).continuousAt),
    actual_london_shifted_coulomb_continuous μ hDim grad hGrad hGBound hGSupp,D⟩

#print axioms actual_london_charge_potential_derivative
#print axioms actual_london_charge_potential_continuity_gradient
end
end LondonLower
