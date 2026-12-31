import CircumradiusOriginalMain
import HessianSpectral

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem actual_rayleigh_eq_hessian_largest_eigenvalue (φ : E→ℝ) (x : E) :
    largestHessianRayleighValue φ x=TruncatedCircumradius.largestHessian φ x := by
  unfold largestHessianRayleighValue TruncatedCircumradius.largestHessian
  congr 1
  apply Set.image_congr
  intro e he
  exact (TruncatedCircumradius.hessianOperator_inner φ x e e).symm

theorem actual_symmetric_hessian_largest_eigenpair (φ : E→ℝ) (x : E)
    (hφ : ContDiffAt ℝ 2 φ x) :
    (∃ e : E,‖e‖=1 ∧ TruncatedCircumradius.hessianOperator φ x e=
      largestHessianRayleighValue φ x • e) ∧
    (∀ (v : E) (ℓ : ℝ),v≠0 → TruncatedCircumradius.hessianOperator φ x v=ℓ • v →
      ℓ≤largestHessianRayleighValue φ x) := by
  rw [actual_rayleigh_eq_hessian_largest_eigenvalue]
  exact ⟨TruncatedCircumradius.largestHessian_eigenpair hφ,
    fun v ℓ hv hE=>TruncatedCircumradius.eigenvalue_le_largestHessian hv hE⟩

theorem actual_spectral_viscosity_supersolution_iff (D : Set E) (μ : ℝ) (u : E→ℝ) :
    LargestHessianViscositySuper D μ u ↔
      TruncatedCircumradius.SpectralSupersolution D μ u := by
  rw [largest_hessian_condition_rayleigh_equivalent]
  constructor
  · intro h x hx φ hφ hle hC
    have H := h x hx φ hC ⟨hφ,hle⟩
    rw [actual_rayleigh_eq_hessian_largest_eigenvalue] at H
    linarith
  · intro h x hx φ hC hT
    have H := h x hx φ hT.1 hT.2 hC
    rw [actual_rayleigh_eq_hessian_largest_eigenvalue]
    linarith

theorem actual_spectral_viscosity_solution_iff (D : Set E) (μ : ℝ) (u : E→ℝ) :
    LargestHessianViscositySolution D μ u ↔
    TruncatedCircumradius.SpectralSupersolution D μ u ∧
      (∀ x∈D,∀ φ : E→ℝ, ContDiffAt ℝ 2 φ x → LowerTestAtH φ u x →
        0≤TruncatedCircumradius.largestHessian φ x+μ*u x) := by
  unfold LargestHessianViscositySolution
  rw [actual_spectral_viscosity_supersolution_iff,viscositySub_rayleigh_iff]
  simp_rw [actual_rayleigh_eq_hessian_largest_eigenvalue]

/-- Literal PRS spectral positive supersolution definition, now joined to
the actual no-external-BGI critical Dirichlet characterization. -/
theorem original_spectral_principal_eq_actual (D : Set E) :
    TruncatedCircumradius.spectralPrincipal D=sSup (admissibleLargestHessianParameters D) := by
  unfold TruncatedCircumradius.spectralPrincipal admissibleLargestHessianParameters
  congr 1
  ext μ
  simp only [mem_setOf_eq,actual_spectral_viscosity_supersolution_iff]

#print axioms actual_rayleigh_eq_hessian_largest_eigenvalue
#print axioms actual_symmetric_hessian_largest_eigenpair
#print axioms actual_spectral_viscosity_supersolution_iff
#print axioms actual_spectral_viscosity_solution_iff
#print axioms original_spectral_principal_eq_actual
end
end Circumradius
