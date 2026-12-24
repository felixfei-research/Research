import LiebActualPhysicalMarginalDirichletRoot

/-! A supported one-particle root yields the singleton configuration graph;
the actual Euclidean two-component norm of two such supported roots has
the same Dirichlet approximation. Thus the paper's residual norm
sqrt(w0²+wB²) is constructed, rather than assuming it is admissible. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X1" => (Fin 1→E)
local notation "I1" => (Fin 1×Fin (d+1))

def ActualPhysicalRootApprox.singletonConfig (F : ActualPhysicalRootApprox d) :
    ActualPhysicalConfigApprox 0 d ℝ := by
  let e := actualSingletonParticleEquiv d
  have hp := actual_singleton_particle_measure (d:=d)
  refine {
    value := fun x=>F.f (e x)
    jet := fun i x=>F.df i.2 (e x)
    approx := fun n x=>F.approx n (e x)
    approxJet := fun n i x=>F.approxJet n i.2 (e x)
    valueMem := F.fMem.comp_measurePreserving hp
    jetMem := fun i=>(F.dfMem i.2).comp_measurePreserving hp
    approxContinuous := fun n=>(F.approxContinuous n).comp actual_singleton_particle_continuous
    approxJetContinuous := fun n i=>(F.approxJetContinuous n i.2).comp actual_singleton_particle_continuous
    approxCompact := ?_
    approxJetCompact := ?_
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · intro n
    have hC := (F.approxCompact n).isCompact.image actual_singleton_particle_symm_continuous
    apply HasCompactSupport.intro hC
    intro x hx
    have hz : e x∉tsupport (F.approx n) := fun h=>hx ⟨e x,h,e.symm_apply_apply x⟩
    by_contra hn
    exact hz (subset_closure hn)
  · intro n i
    have hC := (F.approxJetCompact n i.2).isCompact.image actual_singleton_particle_symm_continuous
    apply HasCompactSupport.intro hC
    intro x hx
    have hz : e x∉tsupport (F.approxJet n i.2) := fun h=>hx ⟨e x,h,e.symm_apply_apply x⟩
    by_contra hn
    exact hz (subset_closure hn)
  · intro n i Z z t
    have hi : i.1=0 := by omega
    simpa only [e,actual_singleton_particle_apply,←hi,Fin.insertNth_apply_same] using F.approxDerivative n i.2 z t
  · apply F.approxStrong.congr'
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs,sq_abs] using (hp.integral_comp e.measurableEmbedding (fun x=>(F.approx n x-F.f x)^2)).symm
  · intro i
    apply (F.approxJetStrong i.2).congr'
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs,sq_abs] using (hp.integral_comp e.measurableEmbedding (fun x=>(F.approxJet n i.2 x-F.df i.2 x)^2)).symm

theorem actual_root_singleton_supported (Ω : Set E) (F : ActualPhysicalRootApprox d)
    (h : ActualRootDirichletSupported Ω F) :
    ActualConfigDirichletSupported (actualPhysicalProductDomain 0 Ω) F.singletonConfig := by
  intro n
  let e := actualSingletonParticleEquiv d
  obtain ⟨S,hS,hSub,hz⟩ := h n
  refine ⟨e.symm '' S,hS.image actual_singleton_particle_symm_continuous,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩ i _
    change (e.symm y) i∈Ω
    simpa only [e,actual_singleton_particle_symm_apply] using hSub hy
  · intro x hx
    have hx' : e x∉S := fun hh=>hx ⟨e x,hh,e.symm_apply_apply x⟩
    change F.approx n (e x)=0 ∧ ∀ i : I1,F.approxJet n i.2 (e x)=0
    exact ⟨(hz _ hx').1,fun i=>(hz _ hx').2 i.2⟩

theorem actual_two_root_Dirichlet_norm (Ω : Set E) (F : Fin 2→ActualPhysicalRootApprox d)
    (hF : ∀ k,ActualRootDirichletSupported Ω (F k)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      (∀ᵐ x ∂volume,(A.f x)^2=∑ k,(F k).f x^2) ∧
      (∫ x,(A.f x)^2)=∑ k,∫ x,((F k).f x)^2 ∧
      (∑ j,∫ x,(A.df j x)^2)≤∑ j,∑ k,∫ x,((F k).df j x)^2 := by
  let D k := (F k).singletonConfig
  let G := actualFiniteConfigApprox D
  have hS : ActualConfigDirichletSupported (actualPhysicalProductDomain 0 Ω) G :=
    actual_finite_config_Dirichlet_supported _ D (fun k=>actual_root_singleton_supported Ω (F k) (hF k))
  obtain ⟨R,hv,hw,hR⟩ := actual_config_Dirichlet_Hilbert_norm _ G hS
  obtain ⟨A,hA,hf,hd⟩ := actual_singleton_Dirichlet_root Ω R hR
  let e := actualSingletonParticleEquiv d
  have hVal : ∀ᵐ x ∂volume,(A.f x)^2=∑ k,(F k).f x^2 := by
    filter_upwards [hf] with x hx
    rw [hx,hv]
    change ‖actualFiniteConfigVector (fun k=>fun y=> (F k).f (e y)) (e.symm x)‖^2=_
    rw [actual_finite_config_vector_sq]
    simp only [MeasurableEquiv.apply_symm_apply]
  have hDer j : ∀ᵐ x ∂volume,(A.df j x)^2≤∑ k,((F k).df j x)^2 := by
    filter_upwards [hd j] with x hx
    rw [hx,hw]
    change (inner ℝ (actualHilbertDirection (G.value (e.symm x))) (G.jet (0,j) (e.symm x)))^2≤_
    have h1 : |inner ℝ (actualHilbertDirection (G.value (e.symm x))) (G.jet (0,j) (e.symm x))|≤‖G.jet (0,j) (e.symm x)‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (actual_Hilbert_direction_bound _))
    have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
    rw [sq_abs] at hh
    apply hh.trans_eq
    change ‖actualFiniteConfigVector (fun k=>fun y=>(F k).df j (e y)) (e.symm x)‖^2=_
    rw [actual_finite_config_vector_sq]
    simp only [MeasurableEquiv.apply_symm_apply]
  refine ⟨A,hA,hVal,?_,?_⟩
  · rw [integral_congr_ae hVal]
    exact integral_finset_sum _ fun k _=>(memLp_two_iff_integrable_sq (F k).fMem.aestronglyMeasurable).mp (F k).fMem
  · apply Finset.sum_le_sum
    intro j _
    have hAI := (memLp_two_iff_integrable_sq (A.dfMem j).aestronglyMeasurable).mp (A.dfMem j)
    have hFI k := (memLp_two_iff_integrable_sq ((F k).dfMem j).aestronglyMeasurable).mp ((F k).dfMem j)
    have hI := integrable_finset_sum Finset.univ (fun k _=>hFI k)
    exact (integral_mono_ae hAI hI (hDer j)).trans_eq (integral_finset_sum _ fun k _=>hFI k)

#print axioms ActualPhysicalRootApprox.singletonConfig
#print axioms actual_root_singleton_supported
#print axioms actual_two_root_Dirichlet_norm
end LiebFiniteSpinSewing
