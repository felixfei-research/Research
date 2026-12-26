import LondonActualAtomicOddGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Genuine odd/odd physical hydrogen pair Coulomb form bound at 3/4.
This directly discharges the sharp spectral-gap inequality on the
actual compact odd-odd trial core, by two slice estimates and Fubini. -/
theorem actual_london_pair_odd_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (ψ:LondonCompactOddPair E):
    (3/4:ℝ)*(∫p:E×E,(ψ.wave p.1 p.2)^2 ∂μ.prod μ)≤londonPairAtomicForm μ b ψ.wave:=by
  have hDim0:0<ψ.radius+1:=by have:=ψ.radius_nonneg;linarith
  have hSuppL:∀x z:E,ψ.radius+1≤‖x‖→ψ.wave x z=0:=fun x z h=>ψ.suppL x z (by linarith only [h])
  have hSuppR:∀x z:E,ψ.radius+1≤‖z‖→ψ.wave x z=0:=fun x z h=>ψ.suppR x z (by linarith only [h])
  have hL:∀z:E,ContDiff ℝ 1 (fun x:E=>ψ.wave x z):=fun z=>ψ.smooth.comp (contDiff_id.prodMk (contDiff_const (c:=z)))
  have hR:∀x:E,ContDiff ℝ 1 (fun z:E=>ψ.wave x z):=fun x=>ψ.smooth.comp ((contDiff_const (c:=x)).prodMk contDiff_id)
  have hLeft:∀z:E,(3/8:ℝ)*(∫x:E,(ψ.wave x z)^2 ∂μ)≤∫x:E,londonPairLeftDensity b ψ.wave x z ∂μ:=by
    intro z
    exact actual_london_hydrogen_odd_gap μ hDim b _ (hL z) hDim0 (fun x hx=>hSuppL x z hx) (fun x=>ψ.oddLeft x z)
  have hRight:∀x:E,(3/8:ℝ)*(∫z:E,(ψ.wave x z)^2 ∂μ)≤∫z:E,londonPairRightDensity b ψ.wave x z ∂μ:=by
    intro x
    exact actual_london_hydrogen_odd_gap μ hDim b _ (hR x) hDim0 (fun z hz=>hSuppR x z hz) (ψ.oddRight x)
  have h:=actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b
  have hMass:Integrable (fun p:E×E=>(ψ.wave p.1 p.2)^2) (μ.prod μ):=h.1.integrable_sq
  have hA:Integrable (fun p:E×E=>londonPairLeftDensity b ψ.wave p.1 p.2) (μ.prod μ):=h.2.2.2.2.1
  have hD:Integrable (fun p:E×E=>londonPairRightDensity b ψ.wave p.1 p.2) (μ.prod μ):=h.2.2.2.2.2
  have hLInt: (3/8:ℝ)*(∫p:E×E,(ψ.wave p.1 p.2)^2 ∂μ.prod μ)≤∫p:E×E,londonPairLeftDensity b ψ.wave p.1 p.2 ∂μ.prod μ:=by
    have HH:=integral_mono (hMass.integral_prod_right.const_mul (3/8:ℝ)) hA.integral_prod_right hLeft
    rw [integral_const_mul,←integral_prod_symm _ hMass,←integral_prod_symm _ hA] at HH
    exact HH
  have hRInt: (3/8:ℝ)*(∫p:E×E,(ψ.wave p.1 p.2)^2 ∂μ.prod μ)≤∫p:E×E,londonPairRightDensity b ψ.wave p.1 p.2 ∂μ.prod μ:=by
    have HH:=integral_mono (hMass.integral_prod_left.const_mul (3/8:ℝ)) hD.integral_prod_left hRight
    rw [integral_const_mul,←integral_prod _ hMass,←integral_prod _ hD] at HH
    exact HH
  unfold londonPairAtomicForm
  rw [integral_add hA hD]
  linarith only [hLInt,hRInt]

#print axioms actual_london_pair_odd_gap
end
end LondonLower
