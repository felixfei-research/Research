import LiebActualFiniteRootDirichletNorm
/-! The exact normalized physical head-density root of any supported
spin-fibre graph, with its mass and kinetic bound. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_physical_spin_density_Dirichlet_root (Ω : Set E) (hΩ : IsOpen Ω)
    (v : X→V) (w : I→X→V)
    (h : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) v w) :
    ∃ S : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω S ∧
      (∀ᵐ x ∂volume,(S.f x)^2=actualSpinPhysicalDensity v x) ∧
      (∫ x,(S.f x)^2)=((N+1:ℕ):ℝ)*(∫ x,‖v x‖^2) ∧
      (∑ j,∫ x,(S.df j x)^2)≤((N+1:ℕ):ℝ)*(∑ j,∫ x,‖w (0,j) x‖^2) := by
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  obtain ⟨G,hv,hw,hG⟩ := (actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr h
  obtain ⟨R,hR,hf,hm,hE⟩ := actual_physical_head_marginal_Dirichlet_root Ω G hG
  rw [hv] at hf hm
  rw [hw] at hE
  let a := Real.sqrt ((N+1:ℕ):ℝ)
  have ha : a^2=((N+1:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  let S := actualScaledPhysicalRoot R a
  have hS := actual_scaled_root_supported Ω R a hR
  have hSf : ∀ᵐ x ∂volume,(S.f x)^2=actualSpinPhysicalDensity v x := by
    filter_upwards [hf] with x hx
    change (a*R.f x)^2=_
    rw [mul_pow,ha,hx,actualSpinPhysicalDensity]
  have hSm : (∫ x,(S.f x)^2)=((N+1:ℕ):ℝ)*(∫ x,‖v x‖^2) := by
    change (∫ x,(a*R.f x)^2)=_
    simp_rw [mul_pow,ha,integral_const_mul,hm]
  have hSE : (∑ j,∫ x,(S.df j x)^2)≤((N+1:ℕ):ℝ)*(∑ j,∫ x,‖w (0,j) x‖^2) := by
    rw [(actual_scaled_root_formula R a).2]
    simp_rw [mul_pow,ha,integral_const_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  exact ⟨S,hS,hSf,hSm,hSE⟩
#print axioms actual_physical_spin_density_Dirichlet_root
end LiebFiniteSpinSewing
