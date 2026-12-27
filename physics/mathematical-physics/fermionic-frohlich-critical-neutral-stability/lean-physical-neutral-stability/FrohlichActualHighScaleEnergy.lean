import FrohlichActualHighScaleDensity
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualLTHighEnergy (u:(κ→PhysSpace)→E)(i:κ):ℝ≥0∞:=
  ∫⁻ r in Ioi 0, ∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂particleVolume κ

theorem actual_fixed_direction_weighted_energy (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)
    (i:κ)(z:PhysSpace):
    (∫⁻ r in Ioi (0:ℝ),ltKernelWeight z*ltScaleWeight r*(∫⁻ X,ltSecondD u i r z X ∂particleVolume κ))≤
      ENNReal.ofReal (actualLTKernel z*Real.log 2*‖z‖^2*actualParticleKinetic u i):=by
  let σ:Measure ℝ:=volume.restrict (Ioi 0)
  have hprod: Measurable (fun r:ℝ=>ltScaleWeight r*(∫⁻ X,ltSecondD u i r z X ∂particleVolume κ)):=
    by
      simp_rw [lt_secondD_integral_eq u hu.continuous hc i]
      exact lt_scale_weight_meas.mul ((actual_second_diff_mass_measurable u hu.continuous hc (particleProbeInsertion i z)).ennreal_ofReal)
  have h0:(∫⁻ r in Ioi (0:ℝ),ltKernelWeight z*ltScaleWeight r*(∫⁻ X,ltSecondD u i r z X ∂particleVolume κ))=
    ltKernelWeight z*(∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal ((r⁻¹)^3*actualSecondDiffMass u (particleProbeInsertion i z) r)):=by
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ hprod]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=volume)] with r hr
    change 0<r at hr
    rw [lt_secondD_integral_eq u hu.continuous hc i r z,ltScaleWeight,←ENNReal.ofReal_mul (by positivity :0≤(r⁻¹)^3)]
  rw [h0]
  refine (mul_le_mul_left' (actual_second_difference_scale_bound u hu hc (particleProbeInsertion i z)) _).trans ?_
  unfold ltKernelWeight
  rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (actual_lt_kernel_nonneg z))]
  apply ENNReal.ofReal_le_ofReal
  have hE:=actual_direction_energy_particle_kinetic u hu hc i z
  have H:=mul_le_mul_of_nonneg_left hE (show 0≤actualLTKernel z*Real.log 2 from
    mul_nonneg (actual_lt_kernel_nonneg _) (Real.log_nonneg (by norm_num)))
  nlinarith only [H]

theorem actual_high_scale_energy_bound (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(i:κ):
    actualLTHighEnergy u i≤ENNReal.ofReal (Real.log 2*actualParticleKinetic u i):=by
  let μ:=particleVolume κ
  let σ:Measure ℝ:=volume.restrict (Ioi 0)
  let F:=fun p:ℝ×PhysSpace=>ltKernelWeight p.2*ltScaleWeight p.1*(∫⁻ X,ltSecondD u i p.1 p.2 X ∂μ)
  have hF:Measurable F:=((lt_kernel_weight_meas.comp measurable_snd).mul (lt_scale_weight_meas.comp measurable_fst)).mul
    (lt_secondD_integral_meas u hu.continuous i)
  unfold actualLTHighEnergy
  change (∫⁻ r,∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂μ ∂σ)≤_
  have H0:(∫⁻ r,∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂μ ∂σ)≤
      ∫⁻ r,∫⁻ z,F (r,z) ∂volume ∂σ:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=volume)] with r hr
    exact actual_high_weighted_mass u hu.continuous i r hr
  refine H0.trans ?_
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine (lintegral_mono (actual_fixed_direction_weighted_energy u hu hc i)).trans ?_
  have hK:0≤actualParticleKinetic u i:=Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))
  have hC:HasCompactSupport (fun z:PhysSpace=>actualLTKernel z*Real.log 2*‖z‖^2*actualParticleKinetic u i):=
    HasCompactSupport.of_support_subset_isCompact actual_lt_kernel_compact.isCompact (fun z hz=>subset_tsupport _ (fun h=>hz (by simp [h])))
  have hI:Integrable (fun z:PhysSpace=>actualLTKernel z*Real.log 2*‖z‖^2*actualParticleKinetic u i) volume:=
    (((actual_lt_kernel_cont.mul continuous_const).mul (continuous_norm.pow 2)).mul continuous_const).integrable_of_hasCompactSupport hC
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun z=>
    mul_nonneg (mul_nonneg (mul_nonneg (actual_lt_kernel_nonneg z) (Real.log_nonneg (by norm_num))) (sq_nonneg _)) hK))]
  apply ENNReal.ofReal_le_ofReal
  have he:(fun z:PhysSpace=>actualLTKernel z*Real.log 2*‖z‖^2*actualParticleKinetic u i)=
      fun z=>(Real.log 2*actualParticleKinetic u i)*(actualLTKernel z*‖z‖^2):=by funext z;ring
  rw [he,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left actual_lt_kernel_second_moment (mul_nonneg (Real.log_nonneg (by norm_num)) hK)).trans_eq (mul_one _)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_fixed_direction_weighted_energy
#print axioms NeutralFrohlichFock.actual_high_scale_energy_bound
