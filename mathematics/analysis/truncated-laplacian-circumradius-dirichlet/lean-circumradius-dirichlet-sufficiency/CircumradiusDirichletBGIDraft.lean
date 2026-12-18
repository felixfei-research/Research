import CircumradiusDirichletStabilityDraft
import CircumradiusDirichletCompactDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact external strict-domain existence input of Birindelli–Galise–Ishii, Theorem 13,
restricted to the largest Hessian eigenvalue with no drift. -/
def StrictBGIExistence (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  2≤Module.finrank ℝ E →
  ∀ D : Set E, IsOpen D → StrictConvex ℝ D → D.Nonempty → IsCompact (closure D) →
    ∃ u : E→ℝ, ContinuousOn u (closure D) ∧ (∀ x∈D,0<u x) ∧
      (∀ x∈closure D, x∉D → u x=0) ∧
      LargestHessianViscositySolution D (sSup (admissibleLargestHessianParameters D)) u

theorem axis_second_const_mul (φ : E→ℝ) (x e : E) (hφ : ContDiffAt ℝ 2 φ x) (a : ℝ) :
    deriv (deriv (fun t : ℝ=>a*φ (x+t • e))) 0 =
      a*deriv (deriv (fun t : ℝ=>φ (x+t • e))) 0 := by
  let γ := fun t : ℝ=>x+t • e
  let ψ := fun t : ℝ=>φ (γ t)
  have hγ : ContDiffAt ℝ 2 γ 0 := by dsimp [γ]; fun_prop
  have hφγ : ContDiffAt ℝ 2 φ (γ 0) := by simpa [γ] using hφ
  have hψ : ContDiffAt ℝ 2 ψ 0 := ContDiffAt.comp (g:=φ) (f:=γ) 0 hφγ hγ
  have he : deriv (fun t=>a*ψ t) =ᶠ[𝓝 0] (fun t=>a*deriv ψ t) :=
    (eventually_first_diff hψ).mono (fun _ hy=>(hy.hasDerivAt.const_mul a).deriv)
  change deriv (deriv (fun t=>a*ψ t)) 0=_
  rw [he.deriv_eq,(contDiffAt_two_deriv_differentiable hψ).hasDerivAt.const_mul a |>.deriv]

set_option maxHeartbeats 1300000 in
theorem viscosity_solution_positive_rescale (D : Set E) (μ a : ℝ) (ha : 0<a)
    (u : E→ℝ) (h : LargestHessianViscositySolution D μ u) :
    LargestHessianViscositySolution D μ (fun x=>a*u x) := by
  constructor
  · intro x hx φ hφ hTest e he
    let ψ := fun y=>a⁻¹*φ y
    have hψ : ContDiffAt ℝ 2 ψ x := hφ.const_smul a⁻¹
    have hTest' : LowerTestAtH u ψ x := by
      refine ⟨?_,?_⟩
      · change a⁻¹*φ x=u x
        rw [hTest.1,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      · filter_upwards [hTest.2] with y hy
        have le := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)
        change a⁻¹*φ y≤a⁻¹*(a*u y) at le
        rwa [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at le
    have heq : ∀ y, φ y=a*ψ y := by
      intro y
      simp only [ψ,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    have h0 := h.1 x hx ψ hψ hTest' e he
    calc
      _ = a*(deriv (deriv (fun t : ℝ=>ψ (x+t • e))) 0+μ*u x) := by
        rw [show (fun t : ℝ=>φ (x+t • e))=(fun t=>a*ψ (x+t • e)) from funext fun t=>heq _,
          axis_second_const_mul ψ x e hψ a]
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le h0
  · intro x hx φ hφ hTest
    let ψ := fun y=>a⁻¹*φ y
    have hψ : ContDiffAt ℝ 2 ψ x := hφ.const_smul a⁻¹
    have hTest' : LowerTestAtH ψ u x := by
      refine ⟨?_,?_⟩
      · change u x=a⁻¹*φ x
        rw [←hTest.1,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      · filter_upwards [hTest.2] with y hy
        have le := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)
        change a⁻¹*(a*u y)≤a⁻¹*φ y at le
        rwa [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at le
    have heq : ∀ y, φ y=a*ψ y := by
      intro y
      simp only [ψ,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    obtain ⟨e,he,h0⟩ := h.2 x hx ψ hψ hTest'
    refine ⟨e,he,?_⟩
    rw [show (fun t : ℝ=>φ (x+t • e))=(fun t=>a*ψ (x+t • e)) from funext fun t=>heq _,
      axis_second_const_mul ψ x e hψ a]
    nlinarith only [mul_nonneg ha.le h0]

set_option maxHeartbeats 1800000 in
theorem normalized_BGI_solution (hBGI : StrictBGIExistence E)
    (hDim : 2≤Module.finrank ℝ E) (D : Set E) (hD : IsOpen D) (hC : StrictConvex ℝ D)
    (hN : D.Nonempty) (hK : IsCompact (closure D)) :
    ∃ U : E→ℝ, ContinuousOn U (closure D) ∧ (∀ x,U x∈Icc (0:ℝ) 1) ∧
      (∃ x∈D,U x=1) ∧ (∀ x∈D,0<U x) ∧ (∀ x∈closure D, x∉D → U x=0) ∧
      LargestHessianViscositySolution D (sSup (admissibleLargestHessianParameters D)) U := by
  classical
  obtain ⟨u,hu,huP,hu0,huS⟩ := hBGI hDim D hD hC hN hK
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

#print axioms normalized_BGI_solution
end
end Circumradius
