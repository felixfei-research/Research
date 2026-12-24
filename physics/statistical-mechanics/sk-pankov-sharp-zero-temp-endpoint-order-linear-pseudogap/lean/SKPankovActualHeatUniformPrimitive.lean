import SKPankovActualHeatSignGaussianValue

/-! Only the original heat-sign comparison and uniform fourth
derivative bound are now used for the Gaussian inputs. The exact
heat-value, value-tail and third-derivative Gaussian envelopes are
computed from them, with explicit uniform constants. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

structure ActualHeatUniformRegularity
    (t₀ L L₄ : ℝ) (γ γp : ℝ → ℝ) (p m A B D₃ D₄ : ℝ → ℝ → ℝ) : Prop where
  gammaNonnegative : ∀ r,0≤γ r
  gammaDerivative : ∀ r∈Ico t₀ 1,HasDerivAt γ (γp r) r
  pNonnegative : ∀ r z,0≤p r z
  magnetizationBound : ∀ r z,|m r z|≤1
  magnetizationOdd : ∀ r z,m r (-z)= -m r z
  magnetizationZero : ∀ r,m r 0=0
  derivativeNonnegative : ∀ r z,0≤A r z
  derivativeContinuous : ∀ r∈Ico t₀ 1,Continuous (A r)
  curvatureContinuous : ∀ r∈Ico t₀ 1,Continuous (B r)
  concavity : ∀ r,ConcaveOn ℝ (Ici 0) (m r)
  magnetizationDerivative : ∀ r z,HasDerivAt (m r) (A r z) z
  secondDerivative : ∀ r∈Ico t₀ 1,∀ z,HasDerivAt (A r) (B r z) z
  thirdDerivative : ∀ r∈Ico t₀ 1,∀ z,HasDerivAt (B r) (D₃ r z) z
  derivativeEnvelope : ∀ r∈Ico t₀ 1,∀ z,A r z≤L/Real.sqrt (1-r)
  tanhBarrier : ∀ r∈Ico t₀ 1,∀ z,0≤z→Real.tanh (γ r*z)≤m r z
  heatBarrier : ∀ r∈Ico t₀ 1,∀ x,0≤x→actualHeatSignErf (x/(Real.sqrt 2*Real.sqrt (1-r)))≤m r x
  fourthDerivative : ∀ r∈Ico t₀ 1,∀ z,HasDerivAt (D₃ r) (D₄ r z) z
  fourthUniform : ∀ r∈Ico t₀ 1,∀ z,|D₄ r z|≤L₄/(Real.sqrt (1-r))^4
  integrableContact : ∀ r∈Ico t₀ 1,Integrable (fun z=>(1-(m r z)^2)*p r z)
  integrableA2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^2)
  integrableA3 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^3)
  integrableA4 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^4)
  integrableB2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(B r z)^2)
  integrableD2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(D₃ r z)^2)
  derivativeCoercivity : ∀ r∈Ico t₀ 1,
    (γ r)^2*(∫ z : ℝ,p r z*(A r z)^4)/1000≤2*γp r*(∫ z : ℝ,p r z*(A r z)^3)

theorem actual_primitive_inputs_from_heat_and_fourth_uniform
    (t₀ L L₄ : ℝ) (hL₄ : 0<L₄) (γ γp : ℝ→ℝ) (p m A B D₃ D₄ : ℝ→ℝ→ℝ)
    (input : ActualHeatUniformRegularity t₀ L L₄ γ γp p m A B D₃ D₄) :
    ActualContactPrimitiveRegularity t₀ 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2))
      L (1/8) (16+3*L₄) γ γp p m A B D₃ := by
  have hPos (r x : ℝ) (hx : 0≤x) : 0≤m r x := by
    have hMono := monotone_of_hasDerivAt_nonneg (input.magnetizationDerivative r) (input.derivativeNonnegative r)
    simpa only [input.magnetizationZero r] using hMono hx
  have hHeat (r : ℝ) (hr : r∈Ico t₀ 1) :
      actualHeatSignErf (1/Real.sqrt 2)≤m r (Real.sqrt (1-r)) ∧
      ∀ x,1-(m r x)^2≤2*Real.exp (-(1/2:ℝ)*(x/Real.sqrt (1-r))^2) :=
    actual_heat_barrier_supplies_gaussian_value (m r) (Real.sqrt (1-r))
      (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)) (input.magnetizationOdd r) (input.magnetizationBound r)
      (hPos r) (input.heatBarrier r hr)
  have hGauss (r : ℝ) (hr : r∈Ico t₀ 1) (z : ℝ) :
      |D₃ r z|≤(16+3*L₄)/(Real.sqrt (1-r))^3*Real.exp (-(1/8:ℝ)*(z/Real.sqrt (1-r))^2) := by
    have h := actual_scaled_third_derivative_gaussian_from_heat_and_uniform_fourth
      (m r) (A r) (B r) (D₃ r) (D₄ r) (Real.sqrt (1-r)) 2 (1/2) L₄
      (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)) (by norm_num) (by norm_num) hL₄.le
      (input.magnetizationOdd r) (input.magnetizationBound r) (hPos r)
      (input.magnetizationDerivative r) (input.secondDerivative r hr) (input.thirdDerivative r hr)
      (input.fourthDerivative r hr) (hHeat r hr).2 (input.fourthUniform r hr) z
    norm_num at h ⊢
    exact h
  exact {
    gammaNonnegative := input.gammaNonnegative
    gammaDerivative := input.gammaDerivative
    pNonnegative := input.pNonnegative
    magnetizationBound := input.magnetizationBound
    magnetizationOdd := input.magnetizationOdd
    magnetizationZero := input.magnetizationZero
    derivativeNonnegative := input.derivativeNonnegative
    derivativeContinuous := input.derivativeContinuous
    curvatureContinuous := input.curvatureContinuous
    concavity := input.concavity
    magnetizationDerivative := input.magnetizationDerivative
    secondDerivative := input.secondDerivative
    thirdDerivative := input.thirdDerivative
    derivativeEnvelope := input.derivativeEnvelope
    tanhBarrier := input.tanhBarrier
    heatValue := fun r hr=>(hHeat r hr).1
    heatDecay := fun r hr=>(hHeat r hr).2
    thirdDerivativeGaussian := hGauss
    integrableContact := input.integrableContact
    integrableA2 := input.integrableA2
    integrableA3 := input.integrableA3
    integrableA4 := input.integrableA4
    integrableB2 := input.integrableB2
    integrableD2 := input.integrableD2
    derivativeCoercivity := input.derivativeCoercivity }

#print axioms actual_primitive_inputs_from_heat_and_fourth_uniform

end
end SKPankov
