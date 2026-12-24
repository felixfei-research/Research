import LiebActualJointPhysicalMarginalRoot

/-! Joint strong continuity of the finite Euclidean norm of genuine
scalar root graphs, including the zero vector. Every nonnegative norm
root representative with the same value class has the same weak jets. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_config_norm_joint_strong {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : ℕ→ActualPhysicalConfigApprox N d H) (F0 : ActualPhysicalConfigApprox N d H)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hJ : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((F n).root x-F0.root x)^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,((F n).rootJet i x-F0.rootJet i x)^2) atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · exact actual_Hilbert_norm_value_strong volume (fun n=>(F n).value) F0.value
      (fun n=>(F n).valueMem.aestronglyMeasurable) F0.valueMem.aestronglyMeasurable
      (fun n=>(memLp_two_iff_integrable_sq_norm ((F n).valueMem.sub F0.valueMem).aestronglyMeasurable).mp
      ((F n).valueMem.sub F0.valueMem)) hF
  · intro i
    exact actual_Hilbert_norm_gradient_strong_without_pointwise volume (fun n=>(F n).value) F0.value
      (fun n=>(F n).jet i) (F0.jet i) (fun n=>(F n).valueMem) F0.valueMem (fun n=>(F n).jetMem i)
      (F0.jetMem i) hF (hJ i) (actual_configuration_Hilbert_jet_locality F0 i)

def actualFiniteRootVectorGraph {M : ℕ} (F : Fin M→ActualPhysicalRootApprox d) : ActualPhysicalConfigApprox 0 d (EuclideanSpace ℝ (Fin M)) :=
  actualFiniteConfigApprox (fun k=>(F k).singletonConfig)

def actualFiniteRootNorm {M : ℕ} (F : Fin M→ActualPhysicalRootApprox d) (x:E) : ℝ :=
  Real.sqrt (∑ k,(F k).f x^2)

theorem actual_finite_root_norm_value_graph {M : ℕ} (F : Fin M→ActualPhysicalRootApprox d) (x:E) :
    (actualFiniteRootVectorGraph F).root ((actualSingletonParticleEquiv d).symm x)=actualFiniteRootNorm F x := by
  let e := actualSingletonParticleEquiv d
  have h : (actualFiniteRootVectorGraph F).root (e.symm x)^2=∑ k,(F k).f x^2 := by
    change ‖actualFiniteConfigVector (fun k=>fun y=>(F k).f (e y)) (e.symm x)‖^2=_
    rw [actual_finite_config_vector_sq]
    simp
  unfold actualFiniteRootNorm
  rw [←h,Real.sqrt_sq (show 0≤(actualFiniteRootVectorGraph F).root (e.symm x) from norm_nonneg _)]

theorem actual_finite_root_norm_graph {M : ℕ} (Ω : Set E) (F : Fin M→ActualPhysicalRootApprox d)
    (hF : ∀ k,ActualRootDirichletSupported Ω (F k)) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualFiniteRootNorm F ∧
      ∀ j,A.df j=ᵐ[volume] (fun x=>(actualFiniteRootVectorGraph F).rootJet (0,j) ((actualSingletonParticleEquiv d).symm x)) := by
  let G := actualFiniteRootVectorGraph F
  have hG : ActualConfigDirichletSupported (actualPhysicalProductDomain 0 Ω) G :=
    actual_finite_config_Dirichlet_supported _ _ (fun k=>actual_root_singleton_supported Ω (F k) (hF k))
  obtain ⟨R,hv,hw,hR⟩ := actual_config_Dirichlet_Hilbert_norm _ G hG
  obtain ⟨A,hA,hf,hd⟩ := actual_singleton_Dirichlet_root Ω R hR
  refine ⟨A,hA,?_,?_⟩
  · filter_upwards [hf] with x hx
    rw [hx,hv,actual_finite_root_norm_value_graph]
  · intro j
    filter_upwards [hd j] with x hx
    rw [hx,hw]

theorem actual_finite_root_vector_joint {M : ℕ} (F : ℕ→Fin M→ActualPhysicalRootApprox d)
    (F0 : Fin M→ActualPhysicalRootApprox d)
    (hF : ∀ k,Tendsto (fun n=>∫ x,((F n k).f x-(F0 k).f x)^2) atTop (𝓝 0))
    (hD : ∀ k j,Tendsto (fun n=>∫ x,((F n k).df j x-(F0 k).df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(actualFiniteRootVectorGraph (F n)).value x-(actualFiniteRootVectorGraph F0).value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖(actualFiniteRootVectorGraph (F n)).jet i x-(actualFiniteRootVectorGraph F0).jet i x‖^2) atTop (𝓝 0) := by
  let e := actualSingletonParticleEquiv d
  have hp := (actual_singleton_particle_measure (d:=d)).symm e
  have hV (k : Fin M) : Tendsto (fun n=>∫ x,((F n k).singletonConfig.value x-(F0 k).singletonConfig.value x)^2) atTop (𝓝 0) := by
    apply (hF k).congr'
    filter_upwards [] with n
    exact hp.integral_comp e.symm.measurableEmbedding (fun x=>((F n k).singletonConfig.value x-(F0 k).singletonConfig.value x)^2)
  have hW (k : Fin M) (i : Fin 1×J) : Tendsto (fun n=>∫ x,((F n k).singletonConfig.jet i x-(F0 k).singletonConfig.jet i x)^2) atTop (𝓝 0) := by
    apply (hD k i.2).congr'
    filter_upwards [] with n
    exact hp.integral_comp e.symm.measurableEmbedding (fun x=>((F n k).singletonConfig.jet i x-(F0 k).singletonConfig.jet i x)^2)
  refine ⟨actual_finite_config_vector_L2_strong _ _ (fun n k=>(F n k).singletonConfig.valueMem)
    (fun k=>(F0 k).singletonConfig.valueMem) hV,?_⟩
  intro i
  exact actual_finite_config_vector_L2_strong _ _ (fun n k=>(F n k).singletonConfig.jetMem i)
    (fun k=>(F0 k).singletonConfig.jetMem i) (fun k=>hW k i)

theorem actual_finite_root_norm_any_choice_joint {M : ℕ} (Ω : Set E) (F : ℕ→Fin M→ActualPhysicalRootApprox d)
    (F0 : Fin M→ActualPhysicalRootApprox d)
    (hFdom : ∀ n k,ActualRootDirichletSupported Ω (F n k)) (hF0dom : ∀ k,ActualRootDirichletSupported Ω (F0 k))
    (hF : ∀ k,Tendsto (fun n=>∫ x,((F n k).f x-(F0 k).f x)^2) atTop (𝓝 0))
    (hD : ∀ k j,Tendsto (fun n=>∫ x,((F n k).df j x-(F0 k).df j x)^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualFiniteRootNorm (F n))
    (hA0f : A0.f=ᵐ[volume] actualFiniteRootNorm F0) :
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  let e := actualSingletonParticleEquiv d
  have hp := (actual_singleton_particle_measure (d:=d)).symm e
  choose R hR hRf hRj using fun n=>actual_finite_root_norm_graph Ω (F n) (hFdom n)
  obtain ⟨R0,hR0,hR0f,hR0j⟩ := actual_finite_root_norm_graph Ω F0 hF0dom
  have hEq n : (A n).f=ᵐ[volume] (R n).f := (hAf n).trans (hRf n).symm
  have hEq0 : A0.f=ᵐ[volume] R0.f := hA0f.trans hR0f.symm
  have hAj n j : (A n).df j=ᵐ[volume] (fun x=>(actualFiniteRootVectorGraph (F n)).rootJet (0,j) (e.symm x)) := by
    filter_upwards [hEq n,actual_root_equality_jet_locality (A n) (R n) j,hRj n j] with x hx hxy hj
    exact (hxy hx).trans hj
  have hA0j j : A0.df j=ᵐ[volume] (fun x=>(actualFiniteRootVectorGraph F0).rootJet (0,j) (e.symm x)) := by
    filter_upwards [hEq0,actual_root_equality_jet_locality A0 R0 j,hR0j j] with x hx hxy hj
    exact (hxy hx).trans hj
  obtain ⟨hG,hGj⟩ := actual_finite_root_vector_joint F F0 hF hD
  obtain ⟨hS,hJ⟩ := actual_config_norm_joint_strong (fun n=>actualFiniteRootVectorGraph (F n)) (actualFiniteRootVectorGraph F0) hG hGj
  refine ⟨?_,?_⟩
  · apply hS.congr'
    filter_upwards [] with n
    rw [←hp.integral_comp e.symm.measurableEmbedding (fun x=>((actualFiniteRootVectorGraph (F n)).root x-(actualFiniteRootVectorGraph F0).root x)^2)]
    apply integral_congr_ae
    filter_upwards [hAf n,hA0f] with x hx hy
    rw [hx,hy,actual_finite_root_norm_value_graph,actual_finite_root_norm_value_graph]
  · intro j
    apply (hJ (0,j)).congr'
    filter_upwards [] with n
    rw [←hp.integral_comp e.symm.measurableEmbedding (fun x=>((actualFiniteRootVectorGraph (F n)).rootJet (0,j) x-(actualFiniteRootVectorGraph F0).rootJet (0,j) x)^2)]
    apply integral_congr_ae
    filter_upwards [hAj n j,hA0j j] with x hx hy
    rw [hx,hy]

#print axioms actual_config_norm_joint_strong
#print axioms actual_finite_root_norm_value_graph
#print axioms actual_finite_root_norm_graph
#print axioms actual_finite_root_vector_joint
#print axioms actual_finite_root_norm_any_choice_joint
end LiebFiniteSpinSewing
