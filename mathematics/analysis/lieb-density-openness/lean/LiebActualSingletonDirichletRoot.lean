import LiebActualHeadFibreConfigGraph

/-! Genuine one-particle scalar root approximation from the singleton
configuration graph. Measurable representatives are chosen explicitly
without changing any L² class, derivative, density or support of the
compact approximants. This gives exactly the root input of the canonical
localized filler. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X1" => (Fin 1→E)
local notation "I1" => (Fin 1×Fin (d+1))

theorem actual_singleton_Dirichlet_root (Ω : Set E) (G : ActualPhysicalConfigApprox 0 d ℝ)
    (hG : ActualConfigDirichletSupported (actualPhysicalProductDomain 0 Ω) G) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] (fun x=>G.value ((actualSingletonParticleEquiv d).symm x)) ∧
      ∀ j,A.df j=ᵐ[volume] (fun x=>G.jet (0,j) ((actualSingletonParticleEquiv d).symm x)) := by
  let e := actualSingletonParticleEquiv d
  have hp := (actual_singleton_particle_measure (d:=d)).symm e
  let f0 (x : E) := G.value (e.symm x)
  let df0 (j : Fin (d+1)) (x : E) := G.jet (0,j) (e.symm x)
  have hf0 : MemLp f0 2 := G.valueMem.comp_measurePreserving hp
  have hd0 j : MemLp (df0 j) 2 := (G.jetMem (0,j)).comp_measurePreserving hp
  let f := hf0.aestronglyMeasurable.mk f0
  let df j := (hd0 j).aestronglyMeasurable.mk (df0 j)
  have hfE : f0=ᵐ[volume] f := hf0.aestronglyMeasurable.ae_eq_mk
  have hdE j : df0 j=ᵐ[volume] df j := (hd0 j).aestronglyMeasurable.ae_eq_mk
  let A n (x : E) := G.approx n (e.symm x)
  let B n j (x : E) := G.approxJet n (0,j) (e.symm x)
  have hS n : ∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,A n x=0 ∧ ∀ j,B n j x=0 := by
    obtain ⟨Q,hQ,hSub,hz⟩ := hG n
    refine ⟨e '' Q,hQ.image actual_singleton_particle_continuous,?_,?_⟩
    · rintro x ⟨y,hy,rfl⟩
      exact hSub hy 0 (Set.mem_univ 0)
    · intro x hx
      have h : e.symm x∉Q := fun h=>hx ⟨e.symm x,h,e.apply_symm_apply x⟩
      exact ⟨(hz _ h).1,fun j=>(hz _ h).2 (0,j)⟩
  have hAC n : HasCompactSupport (A n) := by
    obtain ⟨S,hS,_,hz⟩ := hS n
    exact HasCompactSupport.intro hS (fun x hx=>(hz x hx).1)
  have hBC n j : HasCompactSupport (B n j) := by
    obtain ⟨S,hS,_,hz⟩ := hS n
    exact HasCompactSupport.intro hS (fun x hx=>(hz x hx).2 j)
  have hDer n j z t : HasDerivAt (fun a=>A n (j.insertNth a z)) (B n j (j.insertNth t z)) t := by
    let Y : Fin 0→E := fun x=>Fin.elim0 x
    have he (a : ℝ) : e.symm (j.insertNth a z)=(0:Fin 1).insertNth (j.insertNth a z) Y := by
      funext i
      have hi : i=0 := by omega
      rw [hi,Fin.insertNth_apply_same]
      rfl
    simpa only [A,B,he] using G.approxDerivative n (0,j) Y z t
  have hAS : Tendsto (fun n=>∫ x,(A n x-f x)^2) atTop (𝓝 0) := by
    apply G.approxStrong.congr'
    filter_upwards [] with n
    rw [← (hp.integral_comp e.symm.measurableEmbedding (fun x=>‖G.approx n x-G.value x‖^2))]
    apply integral_congr_ae
    filter_upwards [hfE] with x hx
    change ‖A n x-f0 x‖^2=(A n x-f x)^2
    rw [hx,Real.norm_eq_abs,sq_abs]
  have hBS j : Tendsto (fun n=>∫ x,(B n j x-df j x)^2) atTop (𝓝 0) := by
    apply (G.approxJetStrong (0,j)).congr'
    filter_upwards [] with n
    rw [← (hp.integral_comp e.symm.measurableEmbedding (fun x=>‖G.approxJet n (0,j) x-G.jet (0,j) x‖^2))]
    apply integral_congr_ae
    filter_upwards [hdE j] with x hx
    change ‖B n j x-df0 j x‖^2=(B n j x-df j x)^2
    rw [hx,Real.norm_eq_abs,sq_abs]
  let U : ActualPhysicalRootApprox d := {
    f := f
    df := df
    approx := A
    approxJet := B
    fMeasure := hf0.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    dfMeasure := fun j=>(hd0 j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    fMem := (memLp_congr_ae hfE).mp hf0
    dfMem := fun j=>(memLp_congr_ae (hdE j)).mp (hd0 j)
    approxContinuous := fun n=>(G.approxContinuous n).comp actual_singleton_particle_symm_continuous
    approxJetContinuous := fun n j=>(G.approxJetContinuous n (0,j)).comp actual_singleton_particle_symm_continuous
    approxCompact := hAC
    approxJetCompact := hBC
    approxDerivative := hDer
    approxStrong := hAS
    approxJetStrong := hBS }
  exact ⟨U,hS,hfE.symm,fun j=>(hdE j).symm⟩

#print axioms actual_singleton_Dirichlet_root
end LiebFiniteSpinSewing
