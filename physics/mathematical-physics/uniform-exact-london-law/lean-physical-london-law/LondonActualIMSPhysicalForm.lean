import LondonActualIMSPhysicalCoordinate

namespace LondonLower
noncomputable section
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J K:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def imsPhysicalEnergyDensity (ψ:IMSPosition I K→H) (V:IMSPosition I K→ℝ) (x:IMSPosition I K):ℝ:=
  imsBaseDensity (ψ x) (imsWaveSlope ψ x) (V x)

def imsCorrectedPotential (χ:J→(K→ℝ)→ℝ) (V:IMSPosition I K→ℝ) (x:IMSPosition I K):ℝ:=
  V x-imsShellPotential (imsCutoffSlope χ x)

/-- The actual localized configuration density (not a supplied IMS
readout) equals the pointwise algebraic partition density. -/
theorem actual_ims_physical_density_eq (χ:J→(K→ℝ)→ℝ)(ν:I→J)
    (ψ:IMSPosition I K→H)(V:IMSPosition I K→ℝ)(x:IMSPosition I K)
    (hχ:∀a k j,DifferentiableAt ℝ (fun t=>χ j (Function.update (x a) k t)) (x a k))
    (hψ:∀a k,DifferentiableAt ℝ (fun t=>ψ (imsPhysicalLine x a k t)) (x a k)):
    imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V) x=
      imsCorrectedDensity (imsParticleCutoffs χ x) (imsCutoffSlope χ x) (ψ x)
        (imsWaveSlope ψ x) (V x) ν:=by
  unfold imsPhysicalEnergyDensity imsBaseDensity imsCorrectedDensity imsCorrectedPotential
  have hD:(imsWaveSlope (imsPhysicalState χ ν ψ) x)=fun a k=>
      imsProduct (imsParticleCutoffs χ x) ν • imsWaveSlope ψ x a k+
      imsPartial (imsParticleCutoffs χ x) (imsCutoffSlope χ x k) a ν • ψ x:=by
    funext a k
    exact actual_ims_physical_state_slope χ ν ψ x a k (hχ a k) (hψ a k)
  rw [hD]
  rfl

theorem actual_ims_physical_density_sum (χ:J→(K→ℝ)→ℝ)
    (ψ:IMSPosition I K→H)(V:IMSPosition I K→ℝ)(x:IMSPosition I K)
    (hPart:∀y:K→ℝ,∑ j,(χ j y)^2=1)
    (hχ:∀a k j,DifferentiableAt ℝ (fun t=>χ j (Function.update (x a) k t)) (x a k))
    (hψ:∀a k,DifferentiableAt ℝ (fun t=>ψ (imsPhysicalLine x a k t)) (x a k)):
    (∑ ν:I→J,imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V) x)=
      imsPhysicalEnergyDensity ψ V x:=by
  simp_rw [actual_ims_physical_density_eq χ _ ψ V x hχ hψ]
  exact actual_ims_density_sum (imsParticleCutoffs χ x) (imsCutoffSlope χ x)
    (fun a=>hPart (x a)) (actual_ims_physical_cross χ x hPart hχ) (ψ x) (imsWaveSlope ψ x) (V x)

/-- True IMS identity for a differentiable configuration wave using its
actual coordinate slopes and actual partition multipliers. Any signed
multiplicative potential V is allowed with displayed integrability. -/
theorem actual_ims_physical_form_sum [MeasurableSpace (IMSPosition I K)] (μ:Measure (IMSPosition I K))
    (χ:J→(K→ℝ)→ℝ)(ψ:IMSPosition I K→H)(V:IMSPosition I K→ℝ)
    (hPart:∀y:K→ℝ,∑ j,(χ j y)^2=1)
    (hχ:∀(x:IMSPosition I K) a k j,DifferentiableAt ℝ (fun t=>χ j (Function.update (x a) k t)) (x a k))
    (hψ:∀x a k,DifferentiableAt ℝ (fun t=>ψ (imsPhysicalLine x a k t)) (x a k))
    (hInt:∀ν:I→J,Integrable (imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V)) μ):
    (∑ ν:I→J,∫ x,imsPhysicalEnergyDensity (imsPhysicalState χ ν ψ) (imsCorrectedPotential χ V) x ∂μ)=
      ∫ x,imsPhysicalEnergyDensity ψ V x ∂μ:=by
  rw [←integral_finset_sum _ (fun ν _=>hInt ν)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact actual_ims_physical_density_sum χ ψ V x hPart (hχ x) (hψ x)

/-- True decomposition of the normalized wave mass on the same
configuration chart and the same assignments. -/
theorem actual_ims_physical_mass_sum [MeasurableSpace (IMSPosition I K)] (μ:Measure (IMSPosition I K))
    (χ:J→(K→ℝ)→ℝ)(ψ:IMSPosition I K→H)
    (hPart:∀y:K→ℝ,∑ j,(χ j y)^2=1)
    (hInt:∀ν:I→J,Integrable (fun x=>‖imsPhysicalState χ ν ψ x‖^2) μ):
    (∑ ν:I→J,∫ x,‖imsPhysicalState χ ν ψ x‖^2 ∂μ)=∫ x,‖ψ x‖^2 ∂μ:=by
  rw [←integral_finset_sum _ (fun ν _=>hInt ν)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact actual_ims_localized_norm_partition (imsParticleCutoffs χ x)
    (fun a=>hPart (x a)) (ψ x)

#print axioms actual_ims_physical_density_eq
#print axioms actual_ims_physical_density_sum
#print axioms actual_ims_physical_form_sum
#print axioms actual_ims_physical_mass_sum
end
end LondonLower
