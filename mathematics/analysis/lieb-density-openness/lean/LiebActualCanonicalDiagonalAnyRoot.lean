import LiebActualPositiveSlackScales

/-! The same canonical formula has the shrinking diagonal limit for
*any* residual graph whose squared value is the actual residual.
This transfers the earlier construction's mass and gradient budgets
by equality of squared weak root jets and hence does not rely on
choosing its particular residual witness. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_canonical_sewn_diagonal_any_residual (hN : 0<N) (Ω : Set E) (hΩ : IsOpen Ω)
    (v : ℕ→X→V) (w : ℕ→I→X→V) (v0 : X→V) (w0 : I→X→V)
    (h : ∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (v n) (w n))
    (h0 : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) v0 w0)
    (ell : ℕ→ℝ) (hℓ : ∀ n,0<ell n) (hL : Tendsto ell atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,‖v n x-v0 x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun n=>∫ x,‖w n i x-w0 i x‖^2) atTop (𝓝 0))
    (hScale : Tendsto (fun n=>actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (v n x))/(ell n)^2) atTop (𝓝 0))
    (W0 : ℕ→ActualPhysicalRootApprox d) (hW0 : ∀ n,ActualRootDirichletSupported Ω (W0 n))
    (hWmass : Tendsto (fun n=>(∫ x,((W0 n).f x)^2)/(ell n)^2) atTop (𝓝 0))
    (hWgrad : Tendsto (fun n=>∑ j,∫ x,((W0 n).df j x)^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (hA : ∀ n,ActualRootDirichletSupported Ω (A n))
    (hAf : ∀ n,∀ᵐ x ∂volume,((A n).f x)^2=((W0 n).f x)^2+
      actualSpinPhysicalDensity (actualPhysicalSpinRemoved (ell n) (v n)) x)
    (u : K) (hu : ‖u‖=1) :
    let T n := actualCanonicalSewnWave (ell n) (hℓ n) (v n) (A n) u
    let DT n := actualCanonicalSewnJet (ell n) (hℓ n) (v n) (w n) (A n) u
    Tendsto (fun n=>∫ x,‖T n x-v0 x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖DT n i x-w0 i x‖^2) atTop (𝓝 0) := by
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hCut := actual_physical_spin_shrinking_graph hN _ hDom v w v0 w0 h h0 ell hℓ hL hS hSd hScale
  obtain ⟨R,hR,hRf,hRM,hRS,hRG⟩ := actual_residual_small_from_tube Ω hΩ v w h ell hℓ hL W0 hW0 hWmass hWgrad hCut.2.1 hCut.2.2.1
  have he n : ∀ᵐ x ∂volume,((A n).f x)^2=((R n).f x)^2 := by
    filter_upwards [hAf n,hRf n] with x hx hy
    exact hx.trans hy.symm
  have hM n : (∫ x,((A n).f x)^2)=∫ x,((R n).f x)^2 := integral_congr_ae (he n)
  have hG n : (∑ j,∫ x,((A n).df j x)^2)=∑ j,∫ x,((R n).df j x)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact integral_congr_ae (actual_squared_root_jet_locality (A n) (R n) (he n) j)
  have hAM : Tendsto (fun n=>∫ x,((A n).f x)^2) atTop (𝓝 0) := by simpa only [hM] using hRM
  have hAS : Tendsto (fun n=>(∫ x,((A n).f x)^2)/(ell n)^2) atTop (𝓝 0) := by simpa only [hM] using hRS
  have hAG : Tendsto (fun n=>∑ j,∫ x,((A n).df j x)^2) atTop (𝓝 0) := by simpa only [hG] using hRG
  have hSmall := actual_canonical_filler_small (N:=N) A ell hℓ hAM hAS hAG
  let G n := actualPhysicalSpinRetained (ell n) (v n)
  let DG n := actualPhysicalSpinRetainedJet (ell n) (v n) (w n)
  let J : ℝ→L[ℝ] V := actualSpinFillerInjection u
  let F n := actualCanonicalLatticeFiller N (A n) (ell n) (hℓ n)
  let DF n := actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n)
  have hGM n := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
      ((actual_physical_spin_tube_graphs _ hDom (v n) (w n) (h n) (ell n) (hℓ n)).2.2))
  have h0M := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr h0)
  have hFM n := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
      (actual_spin_embedded_filler_smooth_Dirichlet (N:=N) (s:=s) Ω hΩ (A n) (hA n) (ell n) (hℓ n) u))
  have hFS : Tendsto (fun n=>∫ x,‖J (F n x)-(0:V)‖^2) atTop (𝓝 0) := by
    simpa only [J,F,actual_spin_filler_norm u hu,sub_zero,sq_abs] using hSmall.1
  have hFDS i : Tendsto (fun n=>∫ x,‖J (DF n i x)-(0:V)‖^2) atTop (𝓝 0) := by
    simpa only [J,DF,actual_spin_filler_norm u hu,sub_zero,sq_abs] using hSmall.2 i
  have hT := actual_memLp_add_strong G (fun n x=>J (F n x)) v0 (fun _=>0)
    (fun n=>(hGM n).1) (fun n=>(hFM n).1) h0M.1 MemLp.zero (hCut.2.2.2.1) hFS
  have hTD i := actual_memLp_add_strong (fun n=>DG n i) (fun n x=>J (DF n i x)) (w0 i) (fun _=>0)
    (fun n=>(hGM n).2 i) (fun n=>(hFM n).2 i) (h0M.2 i) MemLp.zero (hCut.2.2.2.2 i) (hFDS i)
  exact ⟨by simpa only [add_zero] using hT,fun i=>by simpa only [add_zero] using hTD i⟩

#print axioms actual_canonical_sewn_diagonal_any_residual
end LiebFiniteSpinSewing
