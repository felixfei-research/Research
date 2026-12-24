import LiebActualGraphWitnessInvariance

/-! At a fixed positive slack, any graph witness of the canonical
nonnegative residual gives the actual same-formula sewn field with
exact target density, normalization and full fermionic exchange. -/
set_option maxHeartbeats 1700000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))

theorem actual_canonical_fixed_sewing (Ω : Set E) (hΩ : IsOpen Ω)
    (δ ell : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) (hℓ : 0<ell)
    (r t : E→ℝ) (v : X→V) (hr : ∀ x,0≤r x) (ht : ∀ x,0≤t x)
    (hDensity : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (hLaw : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ a : ActualSpinString N s,
      v (actualPhysicalPermute σ x) (fun j=>a (σ j))=actualRealPermutationSign σ • v x a)
    (w : Q→I→X→V)
    (hU : ∀ β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent δ r t v β) (w β))
    (A : ActualPhysicalRootApprox d) (hA : ActualRootDirichletSupported Ω A)
    (hAf : A.f=ᵐ[volume] actualCanonicalResidualValue δ ell r t v)
    (u : K) (hu : ‖u‖=1) (hMass : (∫ x,(t x)^2)=((N+1:ℕ):ℝ)) :
    let U := actualPhysicalHeadKeptComponent δ r t v Q0
    let T := actualCanonicalSewnWave ell hℓ U A u
    let DT := actualCanonicalSewnJet ell hℓ U (w Q0) A u
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) T DT ∧
      (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(t x)^2) ∧ (∫ x,‖T x‖^2)=1 ∧
      (∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ a : ActualSpinString N s,
        T (actualPhysicalPermute σ x) (fun j=>a (σ j))=actualRealPermutationSign σ • T x a) := by
  let U := actualPhysicalHeadKeptComponent δ r t v Q0
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hG := (actual_physical_spin_tube_graphs _ hDom U (w Q0) (hU Q0) ell hℓ).2.2
  have hR := actual_canonical_residual_density_identity Ω hΩ δ ell hδ hδ1 hℓ r t v hr ht hDensity w hU
  have hT : ∀ᵐ x ∂volume,actualSpinPhysicalDensity (actualPhysicalSpinRetained ell U) x+(A.f x)^2=(t x)^2 := by
    filter_upwards [hR,hAf] with x hx hy
    rw [hy,add_comm]
    exact hx
  have hMain := actual_finite_spin_sewn_smooth_Dirichlet_exact_density Ω hΩ _ _ hG A hA ell hℓ u hu
    (fun x hx=>actual_physical_spin_tube_separation ell hℓ U x hx) t hT hMass
  have hAlt σ := actual_canonical_sewn_full_exchange ell hℓ A U u σ
    (actual_all_kept_simultaneous_exchange δ r t v σ (actualRealPermutationSign σ) (hLaw σ))
  exact ⟨hMain.1,hMain.2.1,hMain.2.2,hAlt⟩

#print axioms actual_canonical_fixed_sewing
end LiebFiniteSpinSewing
