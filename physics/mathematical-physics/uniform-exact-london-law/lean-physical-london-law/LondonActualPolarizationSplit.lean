import LondonActualPolarizationGreenBound
import LondonActualDirectionalChargePotential
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*}[Fintype J]

/-- Genuine finite charge superposition and pairing expansion for compact
C¹ charges, with every physical pair integrable. This converts the exact
real-space projection bound to the off-site tensor, not a Fourier form. -/
theorem actual_london_polarization_energy_split
    (hDim:Module.finrank ℝ E=3)(ρ:J→E→ℝ)(hρ:∀i,ContDiff ℝ 1 (ρ i))
    {R:ℝ}(hR:0<R)(hS:∀i x,R≤‖x‖→ρ i x=0):
    londonPolarizationEnergy μ (fun x=>∑i,ρ i x)=
      (1/2:ℝ)*∑i,∑j,(∫x,ρ i x*londonChargePotential μ (ρ j) x ∂μ):=by
  let Φ:=fun i=>londonChargePotential μ (ρ i)
  have hShift(i:J)(x:E):Integrable (fun z=>londonCoulombKernel 0 z • ρ i (x+z)) μ:=by
    obtain ⟨B,hB,hBd⟩:=london_cont_compact_bound (ρ i) (hρ i).continuous (hS i)
    exact actual_london_shifted_coulomb_integrable μ hDim (ρ i) (hρ i).continuous hBd (hS i) x
  have hΦ(i:J):Continuous (Φ i):=by
    have H:=actual_london_compact_charge_green_energy μ hDim (ρ i) (londonAtomicGradient (ρ i)) (hρ i).continuous
      (london_atomic_gradient_actual _ (hρ i)).1 (london_atomic_gradient_actual _ (hρ i)).2 hR (hS i)
    exact H.1
  have hL(x:E):londonChargePotential μ (fun z=>∑i,ρ i z) x=∑i,Φ i x:=by
    rw [actual_london_charge_potential_shift];simp_rw [Φ,actual_london_charge_potential_shift]
    unfold londonShiftedCoulomb
    simp only [Finset.smul_sum]
    exact integral_finset_sum _ (fun i _=>hShift i x)
  have hPair(i j:J):Integrable (fun x=>ρ i x*Φ j x) μ:=
    actual_london_compact_scalar_integrable μ _ ((hρ i).continuous.mul (hΦ j)) (R:=R) (fun x hx=>by simp [hS i x hx])
  have hEq:(fun x=>(∑i,ρ i x)*londonChargePotential μ (fun z=>∑i,ρ i z) x)=(fun x=>∑i,∑j,ρ i x*Φ j x):=by
    funext x;rw [hL,Finset.sum_mul];simp_rw [Finset.mul_sum]
  unfold londonPolarizationEnergy
  rw [hEq,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hPair i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hPair _ j)]
  rfl
#print axioms actual_london_polarization_energy_split
end
end LondonLower
