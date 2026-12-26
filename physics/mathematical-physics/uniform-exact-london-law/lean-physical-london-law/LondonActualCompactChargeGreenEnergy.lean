import LondonActualCompactGreenCutoff
import LondonActualGeneralCompactIBP
import LondonActualCoulombFieldL2
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- General compact C¹ scalar charge: actual Coulomb potential and gradient,
whole-space weak Newton and Green energy. No Fourier/Plancherel or signed
finite blob representation is required. The normalization is exactly the
unit-ball Haar volume, so the statement works also for unnormalized measures. -/
theorem actual_london_compact_charge_green_energy
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(grad:E→E)
    (hρ:Continuous ρ)(hGrad:Continuous grad)(hDeriv:∀v,HasFDerivAt ρ (innerSL ℝ (grad v)) v)
    {R:ℝ}(hR:0<R)(hSupp:∀v,R≤‖v‖→ρ v=0):
    let Φ:=londonChargePotential μ ρ
    let F:=londonShiftedCoulomb μ grad
    Continuous Φ ∧ Continuous F ∧ (∀x,HasFDerivAt Φ (innerSL ℝ (F x)) x) ∧
      MemLp F 2 μ ∧ (∫x,‖F x‖^2 ∂μ)=3*μ.real (ball (0:E) 1)*(∫x,ρ x*Φ x ∂μ):=by
  let Φ:=londonChargePotential μ ρ
  let F:=londonShiftedCoulomb μ grad
  obtain ⟨hGS,hGI,C,hC,hGB⟩:=actual_london_compact_test_gradient μ ρ grad hGrad hDeriv hR hSupp
  let R' := R+1
  have hR':0<R':=by unfold R';positivity
  have hρS:∀v,R'≤‖v‖→ρ v=0:=fun v h=>hSupp v (by unfold R' at h;linarith)
  have hρI:=actual_london_compact_scalar_integrable μ ρ hρ hSupp
  obtain ⟨B',hB'⟩:=(isCompact_closedBall (0:E) R').bddAbove_image hρ.norm.continuousOn
  let B:=max 0 B'
  have hB:0≤B:=le_max_left _ _
  have hρB(v:E):‖ρ v‖≤B:=by
    by_cases hv:v∈closedBall (0:E) R'
    · exact (hB' ⟨v,hv,rfl⟩).trans (le_max_right _ _)
    · have H:R'≤‖v‖:=by
        have H':¬dist v (0:E)≤R':=fun H=>hv (mem_closedBall.mpr H)
        rw [dist_zero_right] at H'
        exact (lt_of_not_ge H').le
      rw [hρS v H,norm_zero];exact hB
  obtain ⟨hΦ,hF,hDΦ⟩:=actual_london_charge_potential_continuity_gradient μ hDim ρ grad hρ hGrad hDeriv hC hρB hGB hρS hGS
  have hFI:=actual_london_compact_charge_field_memLp μ hDim ρ grad hρ hGrad hDeriv hρI hGI hC hR' hGB hGS
  have hFirst:=actual_london_point_kernel_first_weak μ hDim ρ grad hρ hGrad hDeriv hρI hGI hB hC hρB hGB hρS hGS
  have hWeak:=actual_london_charge_weak_newton_from_point_kernel μ hDim ρ grad hρ hρI hB hρB _ hFirst
    (actual_london_point_kernel_second_weak μ hDim)
  have hZero:=actual_london_compact_gradient_integral_zero μ ρ grad hρ hGrad hDeriv hρI hGI hC hGB hGS
  let A:=2*(∫v,‖ρ v‖ ∂μ)
  let D:=2*R'*(∫v,‖grad v‖ ∂μ)
  have hA:0≤A:=mul_nonneg (by norm_num) (integral_nonneg (fun _=>norm_nonneg _))
  have hD:0≤D:=mul_nonneg (by positivity) (integral_nonneg (fun _=>norm_nonneg _))
  have hpa:∀u,2*R'≤‖u‖→|Φ u|≤A*‖u‖⁻¹:=by
    intro u hu
    have H:=actual_london_charge_potential_far μ ρ hρ hρI hR' hρS u hu
    exact H.trans_eq (by unfold A;rw [div_eq_mul_inv];ring)
  have hpb:∀u,2*R'≤‖u‖→‖F u‖≤D*(‖u‖⁻¹)^2:=by
    intro u hu
    have H:=actual_london_zero_total_gradient_far μ hDim grad hGrad hGI hR' hGB hGS hZero u hu
    exact H.trans_eq (by unfold D;rw [div_eq_mul_inv,←inv_pow];ring)
  obtain ⟨χ,g,G,hχ,hg,hDχ,h0,h1,hIn,hOut,hgIn,hgOut,hG,hGB'⟩:=actual_london_compact_green_cutoff μ
  have hE:=actual_london_green_energy_from_weak_newton μ hDim ρ Φ χ F g (3*μ.real (ball (0:E) 1))
    hΦ hF hχ hg hDΦ hDχ h0 h1 hIn hOut hgIn hgOut hA hD hG hpa hpb hGB' hρS hFI hWeak
  exact ⟨hΦ,hF,hDΦ,hFI,hE⟩
#print axioms actual_london_compact_charge_green_energy
end
end LondonLower
