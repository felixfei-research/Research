import LiebActualPhysicalSewnDiagonal

/-! The same actual constructed residual roots and canonical localized
fillers give exact normalized sewn physical Dirichlet states, with
strong value and all Cartesian jet convergence through a shrinking tube.
The old residual and projected scaled-mass assumptions are explicit. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_sewn_strong_endpoint_physical (hN : 0<N)
    (Ω : Set E) (hΩ : IsOpen Ω)
    (v : ℕ→X→V) (w : ℕ→I→X→V) (v0 : X→V) (w0 : I→X→V)
    (h : ∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (v n) (w n))
    (h0 : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) v0 w0)
    (ell : ℕ→ℝ) (hℓ : ∀ n,0<ell n) (hL : Tendsto ell atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,‖v n x-v0 x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun n=>∫ x,‖w n i x-w0 i x‖^2) atTop (𝓝 0))
    (hScale : Tendsto (fun n=>actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (v n x))/(ell n)^2) atTop (𝓝 0))
    (target : ℕ→E→ℝ) (W0 : ℕ→ActualPhysicalRootApprox d)
    (hW0 : ∀ n,ActualRootDirichletSupported Ω (W0 n))
    (hOld : ∀ n,∀ᵐ x ∂volume,actualSpinPhysicalDensity (v n) x+((W0 n).f x)^2=(target n x)^2)
    (hWmass : Tendsto (fun n=>(∫ x,((W0 n).f x)^2)/(ell n)^2) atTop (𝓝 0))
    (hWgrad : Tendsto (fun n=>∑ j,∫ x,((W0 n).df j x)^2) atTop (𝓝 0))
    (u : K) (hu : ‖u‖=1) (hMass : ∀ n,(∫ x,(target n x)^2)=((N+1:ℕ):ℝ)) :
    ∃ A : ℕ→ActualPhysicalRootApprox d,
      (∀ n,ActualRootDirichletSupported Ω (A n)) ∧
      let G n := actualPhysicalSpinRetained (ell n) (v n)
      let DG n := actualPhysicalSpinRetainedJet (ell n) (v n) (w n)
      let T n (x : X) := G n x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N (A n) (ell n) (hℓ n) x)
      let DT n (i : I) (x : X) := DG n i x+actualSpinFillerInjection u (actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n) i x)
      (∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (T n) (DT n) ∧
        (∀ᵐ x ∂volume,actualSpinPhysicalDensity (T n) x=(target n x)^2) ∧ (∫ x,‖T n x‖^2)=1) ∧
      Tendsto (fun n=>∫ x,‖T n x-v0 x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖DT n i x-w0 i x‖^2) atTop (𝓝 0) := by
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  have hCut := actual_physical_spin_shrinking_graph hN _ hDom v w v0 w0 h h0 ell hℓ hL hS hSd hScale
  obtain ⟨A,hA,hAf,hAM,hAS,hAG⟩ := actual_residual_small_from_tube Ω hΩ v w h ell hℓ hL W0 hW0 hWmass hWgrad hCut.2.1 hCut.2.2.1
  have hSmall := actual_canonical_filler_small (N:=N) A ell hℓ hAM hAS hAG
  let G n := actualPhysicalSpinRetained (ell n) (v n)
  let DG n := actualPhysicalSpinRetainedJet (ell n) (v n) (w n)
  let J : ℝ→L[ℝ] V := actualSpinFillerInjection u
  let F n := actualCanonicalLatticeFiller N (A n) (ell n) (hℓ n)
  let DF n := actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n)
  have hFinal n := actual_physical_tube_final_sewing Ω hΩ (v n) (w n) (h n) (ell n) (hℓ n) (target n) (W0 n).f (hOld n) (A n) (hA n) (hAf n) u hu (hMass n)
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
  exact ⟨A,hA,hFinal,by simpa only [add_zero] using hT,fun i=>by simpa only [add_zero] using hTD i⟩

#print axioms actual_sewn_strong_endpoint_physical
end LiebFiniteSpinSewing
