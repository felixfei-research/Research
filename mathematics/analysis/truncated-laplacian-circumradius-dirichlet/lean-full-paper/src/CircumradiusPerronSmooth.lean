import CircumradiusPerronSuper

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem smooth_directional_lower_test (u φ : E→ℝ) (x e : E)
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (ht : LowerTestAtH u φ x) :
    deriv (deriv (fun t : ℝ=>φ (x+t • e))) 0≤
      deriv (deriv (fun t : ℝ=>u (x+t • e))) 0 := by
  let γ := fun t : ℝ=>x+t • e
  have hγ : ContDiffAt ℝ 2 γ 0 := by dsimp [γ]; fun_prop
  have hγ0 : γ 0=x := by simp [γ]
  have hu' : ContDiffAt ℝ 2 (u ∘ γ) 0 :=
    (show ContDiffAt ℝ 2 u (γ 0) by rwa [hγ0]).comp 0 hγ
  have hφ' : ContDiffAt ℝ 2 (φ ∘ γ) 0 :=
    (show ContDiffAt ℝ 2 φ (γ 0) by rwa [hγ0]).comp 0 hγ
  have hγlim : Tendsto γ (𝓝 0) (𝓝 x) := by
    rw [←hγ0]
    exact hγ.continuousAt.tendsto
  have hT : LowerTestAt (u ∘ γ) (φ ∘ γ) 0 := by
    refine ⟨?_,hγlim.eventually ht.2⟩
    simpa [Function.comp_def,hγ0] using ht.1
  exact lower_test_second_derivative_le hu' hφ' hT

theorem smooth_rayleigh_implies_lower_test (u φ : E→ℝ) (x e : E) (μ : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x) (he : ‖e‖=1)
    (ht : LowerTestAtH u φ x)
    (hR : largestHessianRayleighValue u x+μ*u x≤0) :
    deriv (deriv (fun t : ℝ=>φ (x+t • e))) 0+μ*u x≤0 := by
  have h1 := smooth_directional_lower_test u φ x e hu hφ ht
  have h2 : actualSecondFrechetRayleigh u x e≤largestHessianRayleighValue u x :=
    le_csSup (rayleighSup_bdd _) ⟨e,by simpa [mem_sphere,dist_eq_norm] using he,rfl⟩
  rw [←actual_rayleigh_matches_directional_derivative u x e hu] at h2
  linarith only [h1,h2,hR]

#print axioms smooth_directional_lower_test
#print axioms smooth_rayleigh_implies_lower_test
end
end Circumradius
