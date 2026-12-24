import LiebActualSmoothDirichletClosure

/-! Actual canonical scalar filler in the C∞_c Dirichlet closure on the
configuration product of an arbitrary open domain. The SAME filler satisfies
the exact density, full Cartesian weak jets, permutation alternation, tube
support, and universal inverse-square kinetic bound proved in the core.
There is no assumption that exterior zero alone implies Dirichlet trace. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_physical_product_domain_open (Ω : Set E) (hΩ : IsOpen Ω) :
    IsOpen (actualPhysicalProductDomain N Ω) := by
  unfold actualPhysicalProductDomain
  exact isOpen_set_pi finite_univ (fun _ _=>hΩ)

theorem actual_canonical_filler_smooth_Dirichlet_graph (Ω : Set E)
    (hΩ : IsOpen Ω) (F : ActualPhysicalRootApprox d)
    (hF : ActualRootDirichletSupported Ω F) (ell : ℝ) (hℓ : 0<ell) :
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualCanonicalLatticeFiller N F ell hℓ) (actualCanonicalLatticeFillerJet N F ell hℓ) :=
  (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
    (actual_canonical_filler_Dirichlet_graph Ω F hF ell hℓ)

theorem actual_canonical_physical_lattice_filler_smooth_domain_core :
    ∃ C : ℝ,0≤C ∧ ∀ (Ω : Set E) (hΩ : IsOpen Ω) (F : ActualPhysicalRootApprox d)
      (hF : ActualRootDirichletSupported Ω F) (ell : ℝ) (hℓ : 0<ell),
      let V := actualCanonicalLatticeFiller N F ell hℓ
      let W := actualCanonicalLatticeFillerJet N F ell hℓ
      ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) V W ∧
      MemLp V 2 ∧ (∀ i,MemLp (W i) 2) ∧
      ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
        (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) V W ∧
      (∀ᵐ x ∂volume,actualPhysicalScalarDensity V x=(F.f x)^2) ∧
      (∀ (σ : Equiv.Perm (Fin (N+1))) x,V (fun i=>x (σ i))=actualRealPermutationSign σ*V x) ∧
      (∀ x,ell<actualPhysicalConfigRadius x→V x=0) ∧
      (∑ i : I,∫ x,(W i x)^2)≤C*((∑ j,∫ x,(F.df j x)^2)+ell⁻¹^2*(∫ x,(F.f x)^2)) := by
  obtain ⟨C,hC,hB⟩ := actual_canonical_physical_lattice_filler_core (d:=d) (N:=N)
  exact ⟨C,hC,fun Ω hΩ F hF ell hℓ=>⟨actual_canonical_filler_smooth_Dirichlet_graph Ω hΩ F hF ell hℓ,hB F ell hℓ⟩⟩

#print axioms actual_physical_product_domain_open
#print axioms actual_canonical_filler_smooth_Dirichlet_graph
#print axioms actual_canonical_physical_lattice_filler_smooth_domain_core
end LiebFiniteSpinSewing
