import LiebActualPhysicalSpinTubeGraph

/-! The actual tube cut preserves the spin-summed physical partial trace:
density of retained plus density of removed equals original density almost
everywhere. The new residual identity and exact sewn target normalization
follow from actual graph membership and the old residual density only. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_physical_tube_density_partition
    (Ω : Set X) (hΩ : IsOpen Ω) (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph Ω v w) (ell : ℝ) (hℓ : 0<ell) :
    ∀ᵐ x ∂volume,actualSpinPhysicalDensity (actualPhysicalSpinRetained ell v) x+
      actualSpinPhysicalDensity (actualPhysicalSpinRemoved ell v) x=actualSpinPhysicalDensity v x := by
  let G := actualPhysicalSpinRetained ell v
  let B := actualPhysicalSpinRemoved ell v
  have hG := (actual_physical_spin_tube_graphs Ω hΩ v w h ell hℓ).2.2
  have hB := (actual_physical_spin_tube_graphs Ω hΩ v w h ell hℓ).1
  have hgMem := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr hG)).1
  have hbMem := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr hB)).1
  filter_upwards [actual_spin_density_slice G hgMem,actual_spin_density_slice B hbMem] with x hx hy
  unfold actualSpinPhysicalDensity
  rw [←mul_add,←integral_add hx hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  exact actual_physical_spin_tube_partition ell v (Fin.cons x y)

theorem actual_physical_spin_tube_new_residual
    (Ω : Set X) (hΩ : IsOpen Ω) (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph Ω v w) (ell : ℝ) (hℓ : 0<ell)
    (target w0 : E→ℝ) (hOld : ∀ᵐ x ∂volume,actualSpinPhysicalDensity v x+(w0 x)^2=(target x)^2) :
    ∀ᵐ x ∂volume,
      actualSpinPhysicalDensity (actualPhysicalSpinRetained ell v) x+
      ((w0 x)^2+actualSpinPhysicalDensity (actualPhysicalSpinRemoved ell v) x)=(target x)^2 := by
  filter_upwards [hOld,actual_physical_tube_density_partition Ω hΩ v w h ell hℓ] with x hx hy
  linarith only [hx,hy]

theorem actual_physical_tube_final_sewing
    (Ω : Set E) (hΩ : IsOpen Ω)
    (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) v w)
    (ell : ℝ) (hℓ : 0<ell) (target w0 : E→ℝ)
    (hOld : ∀ᵐ x ∂volume,actualSpinPhysicalDensity v x+(w0 x)^2=(target x)^2)
    (A : ActualPhysicalRootApprox d) (hA : ActualRootDirichletSupported Ω A)
    (hNew : ∀ᵐ x ∂volume,(A.f x)^2=(w0 x)^2+actualSpinPhysicalDensity (actualPhysicalSpinRemoved ell v) x)
    (u : K) (hu : ‖u‖=1) (hMass : (∫ x,(target x)^2)=((N+1:ℕ):ℝ)) :
    let G := actualPhysicalSpinRetained ell v
    let DG := actualPhysicalSpinRetainedJet ell v w
    let T (x : X) := G x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ x)
    let DT (i : I) (x : X) := DG i x+actualSpinFillerInjection u (actualCanonicalLatticeFillerJet N A ell hℓ i x)
    ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) T DT ∧
      (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2) ∧ (∫ x,‖T x‖^2)=1 := by
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hG := (actual_physical_spin_tube_graphs _ hDom v w h ell hℓ).2.2
  have hR := actual_physical_spin_tube_new_residual _ hDom v w h ell hℓ target w0 hOld
  have hT : ∀ᵐ x ∂volume,actualSpinPhysicalDensity (actualPhysicalSpinRetained ell v) x+(A.f x)^2=(target x)^2 := by
    filter_upwards [hR,hNew] with x hx hy
    rw [hy]
    exact hx
  exact actual_finite_spin_sewn_smooth_Dirichlet_exact_density Ω hΩ _ _ hG A hA ell hℓ u hu
    (fun x hx=>actual_physical_spin_tube_separation ell hℓ v x hx) target hT hMass

#print axioms actual_physical_tube_density_partition
#print axioms actual_physical_spin_tube_new_residual
#print axioms actual_physical_tube_final_sewing
end LiebFiniteSpinSewing
