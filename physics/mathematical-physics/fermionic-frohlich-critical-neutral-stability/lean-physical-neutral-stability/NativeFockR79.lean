import NativeFockR78
import NeutralFrohlichActualSelfRadiusGradient
import NeutralFrohlichActualFixedRadialFrame

/-! The fixed, actual radial cutoff, self radius-gradient and Coulomb
scalar cancellation inserted into the physical Fock local form. The
remaining external step is identification with the ultraviolet-free
Hamiltonian via electronic weak integration by parts. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def fixedEll (x : ι → PhysSpace) (c0 α : ℝ) (i : ι) : PhysSpace → ℝ :=
  let R := localRadius c0 α (nearestSeparation x i)
  scaledShortProfile R (((R)⁻¹)^2) fixedRadialLong (x i)

def fixedShort (x : ι → PhysSpace) (c0 α : ℝ) (i : ι) : PhysSpace → ℝ :=
  let R := localRadius c0 α (nearestSeparation x i)
  scaledShortProfile R (((R)⁻¹)^2) fixedRadialShort (x i)

def fixedLongShift (x : ι → PhysSpace) (c0 α : ℝ) (y : PhysSpace) : ℝ :=
  Real.sqrt α * ∑ i, fixedEll x c0 α i y

def fixedScalarConstant : ℝ :=
  |(∫ y,(fixedRadialLong y)^2)+2*(∫ y,fixedRadialShort y*fixedRadialLong y)|

def fixedScalarPerState (K : ℕ) (x : ι → PhysSpace) (c0 α : ℝ) (ψ : ∀ n, Sector n → E) : ℝ :=
  (α*(∑ i,∑ j ∈ Finset.univ.erase i,(dist (x i) (x j))⁻¹) -
    α*fieldScalar (fixedEll x c0 α) (fixedShort x c0 α))*finiteFockEnergy K ψ

def fixedSelfRadiusDerivative (x : ι → PhysSpace) (c0 α : ℝ) (i : ι) (l : Fin 3) : ℝ :=
  deriv (actualRadiusPath x i i (physBasis l) c0 α) 0

theorem actual_fixedLongShift_memLp (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0<c0) (hα : 0<α) :
    MemLp (fixedLongShift x c0 α) 2 volume := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  have hm : Measurable fixedRadialLong := unit_radial_long_measurable _ hχ
  have hi : Integrable (fun y => ‖fixedRadialLong y‖^2) volume :=
    actual_unit_radial_long_sq_integrable _ hχ hleft hright hχb _ hD hDb
  have hf (i : ι) : MemLp (fixedEll x c0 α i) 2 volume := by
    have hmeas : Measurable (fixedEll x c0 α i) := by
      unfold fixedEll scaledShortProfile
      dsimp only
      exact (hm.comp (by fun_prop)).const_mul _
    exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
      (actual_scaled_profile_sq_integrable _ _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
        _ hi _)
  have H := memLp_finset_sum Finset.univ (fun i _ => hf i)
  simpa only [fixedLongShift, smul_eq_mul] using H.const_smul (Real.sqrt α)

theorem actual_fixedScalarPerState_bound (K : ℕ) (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0<c0) (hα : 0<α) (ψ : ∀ n, Sector n → E) :
    |fixedScalarPerState K x c0 α ψ| ≤
      fixedScalarConstant*α*frameRadiusCost x c0 α*finiteFockEnergy K ψ := by
  have H := actual_fixed_radial_scalar_neutral_bound x hx c0 α hc0 hα
  change |α*(∑ i,∑ j ∈ Finset.univ.erase i,(dist (x i) (x j))⁻¹) -
    α*fieldScalar (fixedEll x c0 α) (fixedShort x c0 α)| ≤ α*fixedScalarConstant*frameRadiusCost x c0 α at H
  unfold fixedScalarPerState
  rw [abs_mul, abs_of_nonneg (finiteFockEnergy_nonneg K ψ)]
  exact (mul_le_mul_of_nonneg_right H (finiteFockEnergy_nonneg K ψ)).trans_eq (by ring)

/-- A.e. electronic configuration version, for the exact fixed physical
profiles, pair Coulomb repulsion, Fock shift and self-radius derivative. -/
theorem actual_fixed_physical_local_coercivity_ae (K : ℕ) (c0 α C : ℝ) (hc0 : 0<c0) (hα : 0<α)
    (ψ : (ι → PhysSpace) → (n : ℕ) → Sector n → E)
    (p : (ι → PhysSpace) → ι → Fin 3 → (n : ℕ) → Sector n → E)
    (hψ : ∀ᵐ X ∂particleVolume ι, ∀ n ≤ K, MemLp (ψ X n) 2 (ν n))
    (hB : ∀ᵐ X ∂particleVolume ι, ∀ n ≤ K, Bosonic (ψ X n))
    (hp : ∀ᵐ X ∂particleVolume ι, ∀ i l n, n ≤ K → MemLp (p X i l n) 2 (ν n))
    (hC1 : 16*shortHUnitTrace fixedRadialH ≤ C)
    (hC2 : 4*shortRUnitTrace fixedRadialD + fixedScalarConstant ≤ C)
    (hcap : C*α*globalRadius c0 α ≤ 1/4) :
    ∀ᵐ X ∂particleVolume ι,
      3/4*physicalLocalKinetic K (p X) + 1/2*shiftedNumberActual K (fixedLongShift X c0 α) (ψ X) -
      C*α*frameRadiusCost X c0 α*finiteFockEnergy K (ψ X) -
      C*α*globalRadius c0 α*(Fintype.card ι : ℝ)*finiteFockEnergy K (ψ X) ≤
      localShiftedFormPhysical K X c0 α fixedRadialH (fixedSelfRadiusDerivative X c0 α)
        fixedRadialD (fixedLongShift X c0 α) (ψ X) (p X) (fixedScalarPerState K X c0 α (ψ X)) := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α, actual_self_radius_gradient_sq_ae (ι:=ι) c0 α,
    hψ,hB,hp] with X hX ha hψX hBX hpX
  exact physical_local_shifted_form_coercivity K X hX.1 c0 α fixedScalarConstant C hc0 hα
    (abs_nonneg _) fixedRadialH (fixedSelfRadiusDerivative X c0 α) fixedRadialD
    (fixedLongShift X c0 α) (ψ X) (p X)
    (unit_radial_H_exterior_zero _ hright) (unit_radial_H_measurable _ hχ)
    (unit_radial_H_sq_integrable _ hχ hright hχb)
    (unit_radial_D_exterior_zero _ hright) (unit_radial_D_measurable _ hχ)
    (unit_radial_D_sq_integrable _ hχ hright _ hD hDb) ha
    (actual_fixedLongShift_memLp X hX.1 c0 α hc0 hα) hψX hBX hpX hC1 hC2 hcap
    (fixedScalarPerState K X c0 α (ψ X))
    (actual_fixedScalarPerState_bound K X hX.1 c0 α hc0 hα (ψ X))

end NeutralFrohlichFock
