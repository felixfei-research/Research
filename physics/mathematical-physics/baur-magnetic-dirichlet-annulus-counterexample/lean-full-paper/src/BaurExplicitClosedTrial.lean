import BaurAnnularClosedTrial
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurExplicitGenericFamily (B:ℝ) (hB:0<B):ActualGenericRadialFamily 3 (actualRadius B a) (actualRadius B b) where
  seam _:=actualRadius B 1
  profile i:={
    U:=actualExplicitU B i
    D:=actualExplicitD B i
    lipschitz:=actual_explicit_radial_closed_lipschitz B hB i
    zeroL:=actual_explicit_radial_endpoint_a B hB i
    zeroR:=actual_explicit_radial_endpoint_b B hB i
    derivative:=fun r hr hs=>actual_explicit_radial_derivative B hB i r hr hs}

theorem baur_explicit_generic_mode_eq (B:ℝ) (hB:0<B) (i:Fin 3):
    actualGenericFamilyMode (baurExplicitGenericFamily B hB) i=actualPlaneZeroExtension B i := rfl

theorem baur_explicit_generic_mass_energy (B:ℝ) (hB:0<B) (i:Fin 3):
    actualGenericFamilyMass (baurExplicitGenericFamily B hB) i=actualModeMass B i ∧
    actualGenericFamilyEnergy B (baurExplicitGenericFamily B hB) i=actualModeEnergy B i := by
  unfold actualGenericFamilyMass actualGenericFamilyEnergy actualModeMass actualModeEnergy
  rw [baur_explicit_generic_mode_eq]
  constructor
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_explicit_annulus_measurable B)] with z hz
    rw [actual_plane_zero_extension_inside B hB i z hz]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_explicit_annulus_measurable B)] with z hz
    have he:actualPlaneZeroExtension B i=ᶠ[𝓝 z] actualExplicitPlaneMode B i := by
      filter_upwards [(actual_explicit_annulus_open B).mem_nhds hz] with w hw
      exact actual_plane_zero_extension_inside B hB i w hw
    unfold actualMagneticEnergyDensity actualMagneticDirectional
    rw [he.fderiv_eq (𝕜:=ℝ),actual_plane_zero_extension_inside B hB i z hz]

theorem baur_explicit_closed_trial (B:ℝ) (hB:0<B):
    ∃ Z:Fin 3→BaurPlaneAmbient,(∀ i,Z i∈baurMagH10 B (actualExplicitAnnulus B)) ∧
      ∀ c:Fin 3→ℂ,c≠0→0<baurMagMass (∑ i,c i•Z i) ∧
        baurMagEnergy (∑ i,c i•Z i)<3*B*baurMagMass (∑ i,c i•Z i) := by
  apply baur_generic_closed_trial B (baurExplicitGenericFamily B hB)
    (actual_radius_positive B a hB a_pos) (actual_radius_monotone B hB (by linarith [a_lt_one,b_bounds.1])) (3*B)
  · intro i; rw [(baur_explicit_generic_mass_energy B hB i).1]
    exact actual_mode_mass_pos B hB i
  · intro i; rw [(baur_explicit_generic_mass_energy B hB i).1,(baur_explicit_generic_mass_energy B hB i).2]
    exact actual_mode_energy_lt B hB i

#print axioms baur_explicit_generic_mass_energy
#print axioms baur_explicit_closed_trial
end BaurAnnulus
