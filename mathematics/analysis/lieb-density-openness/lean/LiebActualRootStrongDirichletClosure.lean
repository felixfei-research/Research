import LiebActualResidualBRegularizationLimit

/-! Scalar physical compact-Dirichlet root graphs are strongly closed
in their actual values and all Cartesian jets. The singleton physical
equivalence transfers the existing graph closure and retains exact
measurable representatives supplied by the caller. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "X1" => (Fin 1→X)
local notation "I1" => (Fin 1×Fin (d+1))
local notation "J" => Fin (d+1)

theorem actual_root_Dirichlet_strong_closed (Ω : Set X) (F : ℕ→ActualPhysicalRootApprox d)
    (hF : ∀ k,ActualRootDirichletSupported Ω (F k))
    (f : X→ℝ) (g : J→X→ℝ) (hfM : Measurable f) (hgM : ∀ j,Measurable (g j))
    (hf : MemLp f 2) (hg : ∀ j,MemLp (g j) 2)
    (hS : Tendsto (fun k=>∫ x,((F k).f x-f x)^2) atTop (𝓝 0))
    (hG : ∀ j,Tendsto (fun k=>∫ x,((F k).df j x-g j x)^2) atTop (𝓝 0)) :
    ∃ B : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω B ∧ B.f=f ∧ B.df=g := by
  let e := actualSingletonParticleEquiv d
  have he := actual_singleton_particle_measure (d:=d)
  let V k : X1→ℝ := fun x=>(F k).f (e x)
  let W k (i : I1) : X1→ℝ := fun x=>(F k).df i.2 (e x)
  let v : X1→ℝ := f ∘ e
  let w (i : I1) : X1→ℝ := g i.2 ∘ e
  have hDom k : ActualConfigDirichletGraph (actualPhysicalProductDomain 0 Ω) (V k) (W k) :=
    ⟨(F k).singletonConfig,rfl,rfl,actual_root_singleton_supported Ω (F k) (hF k)⟩
  have hVs : Tendsto (fun k=>∫ x,‖V k x-v x‖^2) atTop (𝓝 0) := by
    apply hS.congr'
    filter_upwards [] with k
    simpa only [V,v,Function.comp_apply,Real.norm_eq_abs,sq_abs] using
      (he.integral_comp e.measurableEmbedding (fun x=>((F k).f x-f x)^2)).symm
  have hWs i : Tendsto (fun k=>∫ x,‖W k i x-w i x‖^2) atTop (𝓝 0) := by
    apply (hG i.2).congr'
    filter_upwards [] with k
    simpa only [W,w,Function.comp_apply,Real.norm_eq_abs,sq_abs] using
      (he.integral_comp e.measurableEmbedding (fun x=>((F k).df i.2 x-g i.2 x)^2)).symm
  obtain ⟨P,hPv,hPw,hP⟩ := actual_config_Dirichlet_graph_strong_closed _ V W v w hDom
    (hf.comp_measurePreserving he) (fun i=>(hg i.2).comp_measurePreserving he) hVs hWs
  obtain ⟨B,hB,hBf,hBg⟩ := actual_singleton_Dirichlet_root Ω P hP
  have hFae : B.f=ᵐ[volume] f := by
    filter_upwards [hBf] with x hx
    rw [hx,hPv]
    simp [v,e]
  have hGae j : B.df j=ᵐ[volume] g j := by
    filter_upwards [hBg j] with x hx
    rw [hx,hPw]
    simp [w,e]
  let B' : ActualPhysicalRootApprox d := {
    B with
    f := f
    df := g
    fMeasure := hfM
    dfMeasure := hgM
    fMem := hf
    dfMem := hg
    approxStrong := by
      apply B.approxStrong.congr'
      filter_upwards [] with k
      apply integral_congr_ae
      filter_upwards [hFae] with x hx
      rw [hx]
    approxJetStrong := fun j=>by
      apply (B.approxJetStrong j).congr'
      filter_upwards [] with k
      apply integral_congr_ae
      filter_upwards [hGae j] with x hx
      rw [hx] }
  exact ⟨B',hB,rfl,rfl⟩
#print axioms actual_root_Dirichlet_strong_closed
end LiebFiniteSpinSewing
