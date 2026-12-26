import LondonActualNewtonFirstWeak

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual signed smooth charge Green energy, using only the classical
point-kernel normalized divergence formula.
Actual first weak derivative proved by regularization. All convolution integrability, whole-charge weak identity and cutoff
limit are actual theorems. -/
theorem actual_london_signed_green_from_point_divergence
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    (hMass:(∫v,ζ v ∂μ)=1)(hPos:∀v,0≤ζ v)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J)
    (χ:E→ℝ)(gχ:E→E)(hχ:Continuous χ)(hgc:Continuous gχ)
    (hDχ:∀x,HasFDerivAt χ (innerSL ℝ (gχ x)) x)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    (hgIn:∀x,‖x‖≤1→gχ x=0)(hgOut:∀x,2≤‖x‖→gχ x=0)
    {G:ℝ}(hG:0≤G)(hg:∀x,‖gχ x‖≤G)
    (hSecond:LondonPointKernelSecondWeak (E:=E) μ (4*Real.pi)):
    let ρ:=londonSignedDensity ζ w x r T
    let F:=londonShiftedCoulomb μ (londonSignedGradient grad w x r T)
    MemLp F 2 μ ∧
      (∫u,‖F u‖^2 ∂μ)=8*Real.pi*londonCoulombEnergy μ ρ ∧
      0≤londonCoulombEnergy μ ρ:=by
  have hD(v:E):=actual_london_signed_gradient_derivative ζ grad hDeriv w x r hr T v
  have hρ:Continuous (londonSignedDensity ζ w x r T):=continuous_iff_continuousAt.mpr (fun v=>(hD v).continuousAt)
  have hgd:=actual_london_signed_gradient_continuous grad hGrad w x r T
  obtain ⟨hρI,hgdI,hBρ,hBg,hρBound,hgdBound,hρS,hgdS⟩:=
    actual_london_signed_charge_bounds μ ζ grad hζ hGrad hζI hGradI hB hC hBound hGBound hSupp hGSupp w x r hr T
  have hFirst:=actual_london_point_kernel_first_weak μ hDim
    (londonSignedDensity ζ w x r T) (londonSignedGradient grad w x r T)
    hρ hgd hD hρI hgdI hBρ hBg hρBound hgdBound hρS hgdS
  exact actual_london_signed_green_from_point_kernel μ hDim ζ grad hζ hGrad hDeriv hζI hGradI hMass hPos hB hC hBound hGBound
    hSupp hGSupp w x r hr T χ gχ hχ hgc hDχ h0 h1 hInner hOuter hgIn hgOut hG hg hFirst hSecond

#print axioms actual_london_signed_green_from_point_divergence
end
end LondonLower
