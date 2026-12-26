import LondonActualCoulombFieldL2

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

/-- The actual signed defect potential gradient is globally L²,
with genuine physical far bounds for the potential and gradient.
This removes the earlier supplied L² gradient premise. -/
theorem actual_london_signed_charge_field_L2
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J):
    let ρ:=londonSignedDensity ζ w x r T
    let g:=londonSignedGradient grad w x r T
    let Φ:=londonChargePotential μ ρ
    let F:=londonShiftedCoulomb μ g
    let R:=1+∑j∈T,(‖x j‖+r j)
    MemLp F 2 μ ∧ (∫v,g v ∂μ)=0 ∧
      (∀u,2*R≤‖u‖→|Φ u|≤(2/‖u‖)*(∫v,‖ρ v‖ ∂μ)) ∧
      (∀u,2*R≤‖u‖→‖F u‖≤(2*R/‖u‖^2)*(∫v,‖g v‖ ∂μ)):=by
  dsimp only
  have hP(v:E):=actual_london_signed_gradient_derivative ζ grad hDeriv w x r hr T v
  have hρ:Continuous (londonSignedDensity ζ w x r T):=continuous_iff_continuousAt.mpr (fun v=>(hP v).continuousAt)
  have hG:=actual_london_signed_gradient_continuous grad hGrad w x r T
  obtain ⟨hρI,hGI,hBρ,hBg,hρBound,hGB,hρSupp,hGS⟩:=
    actual_london_signed_charge_bounds μ ζ grad hζ hGrad hζI hGradI hB hC hBound hGBound hSupp hGSupp w x r hr T
  have hR:0<1+∑j∈T,(‖x j‖+r j):=by
    have H:0≤∑j∈T,(‖x j‖+r j):=Finset.sum_nonneg (fun j _=>add_nonneg (norm_nonneg _) (hr j).le)
    linarith
  have hZ:=actual_london_compact_gradient_integral_zero μ _ _ hρ hG hP hρI hGI hBg hGB hGS
  refine ⟨actual_london_zero_total_coulomb_memLp μ hDim _ hG hGI hBg hR hGB hGS hZ,hZ,?_,?_⟩
  · intro u hu
    exact actual_london_charge_potential_far μ _ hρ hρI hR hρSupp u hu
  · intro u hu
    exact actual_london_zero_total_gradient_far μ hDim _ hG hGI hR hGB hGS hZ u hu

/-- Actual L² coordinates of the physical Coulomb field, used by
the earlier smoothed neutral defect budget and Fourier pairing. -/
theorem actual_london_field_coordinate_memLp (F:E→E)(hF:MemLp F 2 μ)(e:E):
    MemLp (fun v=>inner ℝ e (F v)) 2 μ:=
  (innerSL ℝ e).comp_memLp' hF

#print axioms actual_london_signed_charge_field_L2
#print axioms actual_london_field_coordinate_memLp
end
end LondonLower
