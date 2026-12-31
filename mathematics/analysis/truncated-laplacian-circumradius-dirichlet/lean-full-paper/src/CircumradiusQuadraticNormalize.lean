import CircumradiusPerronCriticalLimit
import CircumradiusDirichletDomainDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
set_option maxHeartbeats 1800000 in
theorem normalized_critical_quadratic_solution (D : Set E) (hD : IsOpen D) (hC : Convex ℝ D)
    (hQuad : HasPhysicalQuadraticBoundary D)
    (hN : D.Nonempty) (hK : IsCompact (closure D)) :
    ∃ U : E→ℝ, ContinuousOn U (closure D) ∧ (∀ x,U x∈Icc (0:ℝ) 1) ∧
      (∃ x∈D,U x=1) ∧ (∀ x∈D,0<U x) ∧ (∀ x∈closure D, x∉D → U x=0) ∧
      LargestHessianViscositySolution D (sSup (admissibleLargestHessianParameters D)) U := by
  classical
  obtain ⟨c,hmin,hμ⟩ := largest_hessian_principal_eigenvalue_eq_circumradius D hD hC
    (hK.isBounded.subset subset_closure) hN
  obtain ⟨u,hu,huP,hu0,huS⟩ := physical_critical_quadratic_domain_mode D hD hC hK hN hQuad c hmin
  rw [←hμ] at huS
  obtain ⟨x,hx,hxM⟩ := hK.exists_isMaxOn (hN.mono subset_closure) hu
  have hux : 0<u x := by
    obtain ⟨y,hy⟩ := hN
    exact (huP y hy).trans_le (hxM (subset_closure hy))
  have hxD : x∈D := by by_contra! h; exact hux.ne' (hu0 x hx h)
  let a := (u x)⁻¹
  let V := fun y=>a*u y
  let U := (closure D).indicator V
  have ha : 0<a := inv_pos.mpr hux
  have hVbound (y : E) (hy : y∈closure D) : V y∈Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg ha.le ?_,?_⟩
    · by_cases hyD : y∈D
      · exact (huP y hyD).le
      · rw [hu0 y hy hyD]
    · have hh := mul_le_mul_of_nonneg_left (hxM hy) ha.le
      simpa [a,V,inv_mul_cancel₀ hux.ne'] using hh
  have hEq (y : E) (hy : y∈closure D) : U y=V y := indicator_of_mem hy _
  refine ⟨U,((hu.const_smul a) : ContinuousOn V (closure D)).congr hEq,?_ ,
    ⟨x,hxD,?_⟩,?_ ,?_ ,?_⟩
  · intro y
    by_cases hy : y∈closure D
    · rw [hEq y hy]; exact hVbound y hy
    · simp [U,indicator_of_notMem hy]
  · rw [hEq x hx]; exact inv_mul_cancel₀ hux.ne'
  · intro y hy
    rw [hEq y (subset_closure hy)]
    exact mul_pos ha (huP y hy)
  · intro y hy hyD
    rw [hEq y hy]
    simp [V,hu0 y hy hyD]
  have hs := viscosity_solution_positive_rescale D _ a ha u huS
  constructor
  · intro z hz φ hφ ht
    have hEz : ∀ᶠ y in 𝓝 z,U y=V y :=
      (show ∀ᶠ y in 𝓝 z,y∈D from hD.mem_nhds hz).mono fun y hy=>hEq y (subset_closure hy)
    rw [hEq z (subset_closure hz)]
    exact hs.1 z hz φ hφ ⟨ht.1.trans (hEq z (subset_closure hz)),
      (ht.2.and hEz).mono (fun y h=>by
        change φ y≤V y
        rw [←h.2]
        exact h.1)⟩
  · intro z hz φ hφ ht
    have hEz : ∀ᶠ y in 𝓝 z,U y=V y :=
      (show ∀ᶠ y in 𝓝 z,y∈D from hD.mem_nhds hz).mono fun y hy=>hEq y (subset_closure hy)
    rw [hEq z (subset_closure hz)]
    exact hs.2 z hz φ hφ ⟨(hEq z (subset_closure hz)).symm.trans ht.1,
      (ht.2.and hEz).mono (fun y h=>by
        change V y≤φ y
        rw [←h.2]
        exact h.1)⟩

#print axioms normalized_critical_quadratic_solution
end
end Circumradius
