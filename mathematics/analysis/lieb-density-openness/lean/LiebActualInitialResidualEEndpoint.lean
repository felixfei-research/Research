import LiebActualInitialResidualMassRate

/-! Original slack scale ell=E^(1/4), with old residual mass O(E)
and vanishing gradient derived from the supported b and tail-bit
component graphs. Their actual weighted product realization is the
remaining independent input, not an assumption about W itself. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "Espace" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→Espace)
local notation "V" => ActualSpinFibre N s K
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))
local notation "Q'" => {β : Q // β≠Q0}

theorem actual_physical_constructed_old_residual_small (Ω : Set Espace) (hΩ : IsOpen Ω)
    (r a : ℕ→Espace→ℝ) (v : ℕ→X→V) (w : ℕ→Q→I→X→V)
    (E : ℕ→ℝ) (hE : ∀ k,0<E k) (hEL : Tendsto E atTop (𝓝 0))
    (hr : ∀ k x,0≤r k x) (ha : ∀ k x,0≤a k x)
    (hrm : ∀ k,Measurable (r k)) (ham : ∀ k,Measurable (a k))
    (hrL : ∀ k,MemLp (r k) 2) (haL : ∀ k,MemLp (a k) 2) (hv : ∀ k,MemLp (v k) 2)
    (hDensity : ∀ k,∀ᵐ x ∂volume,(r k x)^2=actualSpinPhysicalDensity (v k) x)
    (hSym : ∀ (k : ℕ) (σ : Equiv.Perm J),∀ᵐ x ∂volume,‖v k (actualPhysicalPermute σ x)‖=‖v k x‖)
    (hRmass : ∀ k,(∫ x,(r k x)^2)=((N+1:ℕ):ℝ))
    (hAmass : ∀ k,(∫ x,(a k x)^2)=((N+1:ℕ):ℝ))
    (hClose : ∀ k,Real.sqrt (∫ x,(a k x-r k x)^2)≤E k)
    (b : ℕ→ActualPhysicalRootApprox d) (hb : ∀ k,ActualRootDirichletSupported Ω (b k))
    (hbval : ∀ k,∀ᵐ x ∂volume,(b k).f x=slackB (min (1/2) (Real.sqrt (E k))) (r k x) (a k x))
    (hbgrad : Tendsto (fun k=>∑ j,∫ x,((b k).df j x)^2) atTop (𝓝 0))
    (hU : ∀ (k : ℕ) (β : Q),ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPhysicalHeadKeptComponent (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k) β) (w k β))
    (hUgrad : ∀ β : Q',∀ j,Tendsto (fun k=>∫ x,‖w k β.val (0,j) x‖^2) atTop (𝓝 0)) :
    ∃ W : ℕ→ActualPhysicalRootApprox d,
      (∀ k,ActualRootDirichletSupported Ω (W k)) ∧
      (∀ k,∀ᵐ x ∂volume,((W k).f x)^2+actualSpinPhysicalDensity
        (actualPhysicalHeadKeptComponent (min (1/2) (Real.sqrt (E k))) (r k) (a k) (v k) Q0) x=(a k x)^2) ∧
      Tendsto (fun k=>(∫ x,((W k).f x)^2)/(Real.sqrt (Real.sqrt (E k)))^2) atTop (𝓝 0) ∧
      Tendsto (fun k=>∑ j,∫ x,((W k).df j x)^2) atTop (𝓝 0) := by
  classical
  let δ k := min (1/2:ℝ) (Real.sqrt (E k))
  have hδ k : 0≤δ k := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hδ1 k : δ k≤1 := (min_le_left _ _).trans (by norm_num)
  let U k := actualPhysicalHeadKeptComponent (δ k) (r k) (a k) (v k)
  choose W hW hWf hWm hWE using fun k=>actual_physical_initial_residual_Dirichlet_root Ω hΩ
    (δ k) (r k) (a k) (v k) (hδ k) (hδ1 k) (hr k) (ha k) (hDensity k) (b k) (hb k) (hbval k) (w k) (hU k)
  refine ⟨W,hW,hWf,?_,?_⟩
  · let C : ℝ := ((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)+2*Real.sqrt ((N+1:ℕ):ℝ))
    have hC : 0≤C := by positivity
    have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
    have hM k : MemLp (U k Q0) 2 := (actual_config_Dirichlet_graph_memLp _ _ _
      ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr (hU k Q0))).1
    have hBound k : (∫ x,((W k).f x)^2)≤C*E k := by
      refine (actual_physical_initial_residual_mass_bound (δ k) (r k) (a k) (v k)
        (hδ k) (hδ1 k) (hr k) (ha k) (hrm k) (ham k) (hrL k) (haL k) (hv k)
        (hDensity k) (hSym k) ((hRmass k).trans (hAmass k).symm) (hM k) (W k) (hWf k)).trans ?_
      have h := actual_slack_mass_rate_from_E volume (r k) (a k) (E k) ((N+1:ℕ):ℝ) (hE k).le (by positivity)
        (hr k) (ha k) (hrm k) (ham k) (hrL k) (haL k) (hAmass k) (hClose k)
      change ((N+1:ℕ):ℝ)*(∫ x,(slackB (δ k) (r k x) (a k x))^2)≤_
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold C; ring)
    have hs : Tendsto (fun k=>C*Real.sqrt (E k)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto _).comp hEL
      simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using h.const_mul C
    apply squeeze_zero (fun _=>div_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)) _ hs
    intro k
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (hE k))).mpr
    rw [mul_assoc,←pow_two,Real.sq_sqrt (hE k).le]
    exact hBound k
  · have hS := tendsto_finset_sum (Finset.univ : Finset Q') (fun β _=>tendsto_finset_sum (Finset.univ : Finset (Fin (d+1))) (fun j _=>hUgrad β j))
    have ht : Tendsto (fun k=>(∑ j,∫ x,((b k).df j x)^2)+((N+1:ℕ):ℝ)*
      ∑ β : Q',∑ j,∫ x,‖w k β.val (0,j) x‖^2) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero,mul_zero,add_zero] using hbgrad.add (hS.const_mul ((N+1:ℕ):ℝ))
    exact squeeze_zero (fun _=>Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))) hWE ht
#print axioms actual_physical_constructed_old_residual_small
end LiebFiniteSpinSewing
