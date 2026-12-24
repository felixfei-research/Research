import LiebActualProjectedFermionicShrinking

/-! The original fermionic physical shrinking endpoint no longer requires a separate scaled tube-mass hypothesis. Only actual exchange oddness and the explicit old residual data remain. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "I" => (Fin (m+2)×Fin (d+1))
local notation "V" => ActualSpinFibre (m+1) s K

theorem actual_fermionic_sewn_strong_endpoint_physical
    (Ω : Set E) (hΩ : IsOpen Ω)
    (v : ℕ→X→V) (w : ℕ→I→X→V) (v0 : X→V) (w0 : I→X→V)
    (h : ∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) (v n) (w n))
    (h0 : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) v0 w0)
    (ell : ℕ→ℝ) (hℓ : ∀ n,0<ell n) (hL : Tendsto ell atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,‖v n x-v0 x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun n=>∫ x,‖w n i x-w0 i x‖^2) atTop (𝓝 0))
    (hOdd : ∀ k,∀ᵐ x : X ∂volume,∀ a : ActualSpinString (m+1) s,
      (v k (actualFirstParticleExchange x)) (fun j=>a (Equiv.swap (0:Fin (m+2)) 1 j))= -v k x a)
    (target : ℕ→E→ℝ) (W0 : ℕ→ActualPhysicalRootApprox d)
    (hW0 : ∀ n,ActualRootDirichletSupported Ω (W0 n))
    (hOld : ∀ n,∀ᵐ x ∂volume,actualSpinPhysicalDensity (v n) x+((W0 n).f x)^2=(target n x)^2)
    (hWmass : Tendsto (fun n=>(∫ x,((W0 n).f x)^2)/(ell n)^2) atTop (𝓝 0))
    (hWgrad : Tendsto (fun n=>∑ j,∫ x,((W0 n).df j x)^2) atTop (𝓝 0))
    (u : K) (hu : ‖u‖=1) (hMass : ∀ n,(∫ x,(target n x)^2)=((m+2:ℕ):ℝ)) :
    ∃ A : ℕ→ActualPhysicalRootApprox d,
      (∀ n,ActualRootDirichletSupported Ω (A n)) ∧
      let G n := actualPhysicalSpinRetained (ell n) (v n)
      let DG n := actualPhysicalSpinRetainedJet (ell n) (v n) (w n)
      let T n (x : X) := G n x+actualSpinFillerInjection u (actualCanonicalLatticeFiller (m+1) (A n) (ell n) (hℓ n) x)
      let DT n (i : I) (x : X) := DG n i x+actualSpinFillerInjection u (actualCanonicalLatticeFillerJet (m+1) (A n) (ell n) (hℓ n) i x)
      (∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) (T n) (DT n) ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity (T n) x=(target n x)^2) ∧ (∫ x,‖T n x‖^2)=1) ∧
      Tendsto (fun n=>∫ x,‖T n x-v0 x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖DT n i x-w0 i x‖^2) atTop (𝓝 0) := by
  have hDom := actual_physical_product_domain_open (N:=m+1) Ω hΩ
  have hScale := actual_projected_fermionic_scaled_tube_vanishes (actualPhysicalProductDomain (m+1) Ω) hDom
    v w w0 v0 h h0 hOdd ell hℓ hL hSd
  exact actual_sewn_strong_endpoint_physical (Nat.zero_lt_succ m) Ω hΩ v w v0 w0 h h0 ell hℓ hL hS hSd hScale target W0 hW0 hOld hWmass hWgrad u hu hMass
#print axioms actual_fermionic_sewn_strong_endpoint_physical
end LiebFiniteSpinSewing
