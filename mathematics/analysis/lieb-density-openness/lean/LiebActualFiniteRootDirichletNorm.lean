import LiebActualFermionicSewnEndpoint

/-! The finite physical Sobolev root list used by Eq. (4), using
the literal finite Hilbert norm graph and Dirichlet support. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
theorem actual_finite_root_Dirichlet_norm {M : ℕ} (Ω : Set E) (F : Fin M→ActualPhysicalRootApprox d)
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

#print axioms actual_finite_root_Dirichlet_norm
end LiebFiniteSpinSewing
