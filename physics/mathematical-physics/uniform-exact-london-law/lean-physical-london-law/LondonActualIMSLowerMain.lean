import LondonActualIMSAssignment

namespace LondonLower
noncomputable section
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {S I B:Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Fintype B]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace (IMSPosition S (Fin 3))]

/-- Main London lower bound for the actual differentiable 3-dimensional
finite-particle coordinate wave. The mass and energy assignment sums
are now theorems of the literal IMS product, not supplied readouts.
Local hydrogen/smearing/spectral/CCR form estimates are still explicit
in the relative AssignmentReadout input. -/
theorem actual_london_lower_smooth_IMS_main
    (μ:Measure (IMSPosition S (Fin 3))) (χ:Option S→(Fin 3→ℝ)→ℝ)
    (ψ:IMSPosition S (Fin 3)→H)(V:IMSPosition S (Fin 3)→ℝ)
    (r:S→S→ℝ)(s e:S→ℝ)(nearest:S→S)
    {C6 ε η:ℝ} (hC6:0≤C6) (hε:0≤ε) (hη:0≤η)
    (hne:∀i,nearest i≠i) (hs:∀i,s i=r i (nearest i))
    (hBase:∀i,|e i+1/2|≤ε*((s i)^6)⁻¹)
    (hPart:∀ y:Fin 3→ℝ,∑ j,(χ j y)^2=1)
    (hχ:∀(x:IMSPosition S (Fin 3)) a k j,
      DifferentiableAt ℝ (fun t=>χ j (Function.update (x a) k t)) (x a k))
    (hψ:∀x a k,DifferentiableAt ℝ (fun t=>ψ (imsPhysicalLine x a k t)) (x a k))
    (hNorm:(∫ x,‖ψ x‖^2 ∂μ)=1)
    (hMassInt:∀ν:S→Option S,Integrable (fun x=>‖imsPhysicalState χ ν ψ x‖^2) μ)
    (hEnergyInt:∀ν:S→Option S,
      Integrable (imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V)) μ)
    (provide:∀ν:S→Option S,AssignmentReadout (I:=I) (H:=B) r (C6+η) (∑ i,e i)
      (∫ x,‖imsPhysicalState χ ν ψ x‖^2 ∂μ)
      (∫ x,imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V) x ∂μ)):
    (∫ x,imsPhysicalEnergyDensity ψ V x ∂μ)+(Fintype.card S:ℝ)/2+C6*londonWeight r ≥
      -(η+2*ε)*londonWeight r :=by
  have hMass:=actual_ims_physical_mass_sum μ χ ψ hPart hMassInt
  rw [hNorm] at hMass
  have hEnergy:=actual_ims_physical_form_sum μ χ ψ V hPart hχ hψ hEnergyInt
  exact actual_london_lower_relative_main r s e nearest
    (fun ν:S→Option S=>∫ x,‖imsPhysicalState χ ν ψ x‖^2 ∂μ)
    (fun ν:S→Option S=>∫ x,imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V) x ∂μ)
    hC6 hε hη hne hs hBase hMass hEnergy provide

#print axioms actual_london_lower_smooth_IMS_main
end
end LondonLower
