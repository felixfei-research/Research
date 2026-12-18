import CircumradiusDirichletBoundaryDraft
import CircumradiusDirichletDomainDraft
import CircumradiusDirichletPositiveDraft
import CircumradiusDirichletBGIDraft
import CircumradiusCriticalDirichletNecessity

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

def IsCriticalDirichletMode (Ω : Set E) (c : E) (u : E→ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x∈Ω,0<u x) ∧ (∀ x∈frontier Ω,u x=0) ∧
    LargestHessianViscositySolution Ω ((Real.pi/(2*enclosingRadiusAt (closure Ω) c))^2) u

set_option maxHeartbeats 3200000 in
theorem critical_dirichlet_mode_exists_of_interior_circumcenter
    (hBGI : StrictBGIExistence E) (hDim : 2≤Module.finrank ℝ E)
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hK : IsCompact (closure Ω))
    (c : E) (hc : c∈Ω) (hMin : ∀ y,enclosingRadiusAt (closure Ω) c≤enclosingRadiusAt (closure Ω) y) :
    ∃ u, IsCriticalDirichletMode Ω c u := by
  classical
  let R := enclosingRadiusAt (closure Ω) c
  let k := Real.pi/(2*R)
  have hN : Ω.Nonempty := ⟨c,hc⟩
  have hR : 0<R := positive_circumradius Ω hΩ hK hN c
  have hRad (x : E) (hx : x∈closure Ω) : ‖x-c‖≤R :=
    enclosingRadiusAt_upper (closure Ω) hK (hN.mono subset_closure) c x hx
  obtain ⟨D,hD,hAll⟩ := compact_strict_convex_exhaustion_at Ω hΩ hC hK c hc
  have hDΩ (n : ℕ) : D n⊆Ω := subset_closure.trans (hD n).2.2.2.2
  have hRlim := enclosing_radii_exhaustion_limit Ω hΩ hC hK c hc hMin D
    (fun n=>⟨(hD n).2.2.1,(hD n).2.2.2.1,(hD n).2.2.2.2⟩) hAll
  let μs := fun n=>sSup (admissibleLargestHessianParameters (D n))
  have hμEq (n : ℕ) : μs n=(Real.pi/(2*minimumEnclosingRadius (closure (D n))))^2 := by
    have hDn := hD n
    have hB : Bornology.IsBounded (D n) := hDn.2.2.2.1.isBounded.subset subset_closure
    obtain ⟨b,hb,he⟩ := largest_hessian_principal_eigenvalue_eq_circumradius (D n) hDn.1
      hDn.2.1.convex hB ⟨c,hDn.2.2.1⟩
    rw [minimumEnclosingRadius_eq_of_minimizer _ hDn.2.2.2.1 ⟨c,subset_closure hDn.2.2.1⟩ b hb]
    exact he
  have hμN (n : ℕ) : 0≤μs n := hμEq n ▸ sq_nonneg _
  have hμ : Tendsto μs atTop (𝓝 (k^2)) := by
    rw [show μs=(fun n=>(Real.pi/(2*minimumEnclosingRadius (closure (D n))))^2) from funext hμEq]
    have h2 := ((tendsto_const_nhds (x:=Real.pi)).div (hRlim.const_mul 2)
        (mul_ne_zero (by norm_num) hR.ne')).pow 2
    exact h2
  have hBGI' (n : ℕ) := normalized_BGI_solution hBGI hDim (D n) (hD n).1 (hD n).2.1
    ⟨c,(hD n).2.2.1⟩ (hD n).2.2.2.1
  choose U hUcont hUbd hUx hUp hU0 hUs using hBGI'
  have hConc (n : ℕ) : ConcaveOn ℝ (D n) (U n) :=
    largest_hessian_super_concave (D n) (hD n).1 (hD n).2.1.convex (μs n) (hμN n) (U n)
      ((hUcont n).mono subset_closure).lowerSemicontinuousOn (hUp n) (hUs n).1
  obtain ⟨L,u,hL,hLt,hUlimB,hUlim⟩ := bounded_pointwise_cluster U hUbd
  letI : L.NeBot := hL
  have hlocal0 := eventual_local_lipschitz_from_concavity Ω hΩ D U hUbd hConc hAll
  have hlocal (x : E) (hx : x∈Ω) : ∃ r : ℝ, ∃ C : ℝ≥0, 0<r ∧ ball x r⊆Ω ∧
      ∀ᶠ i in L, LipschitzOnWith C (U i) (ball x r) := by
    obtain ⟨r,C,hr,hsub,hLx⟩ := hlocal0 x hx
    exact ⟨r,C,hr,hsub,hLx.filter_mono hLt⟩
  obtain ⟨huC,huniform⟩ := uniform_compact_limit_of_eventual_local_lipschitz L Ω U u
    (fun x _=>hUlim x) hlocal
  have hDC (K : Set E) (hKC : IsCompact K) (hKΩ : K⊆Ω) :
      ∀ᶠ i in L, K⊆D i ∧ ContinuousOn (U i) K :=
    ((hAll K hKC hKΩ).filter_mono hLt).mono (fun n hn=>⟨hn,(hUcont n).mono (hn.trans subset_closure)⟩)
  have hSol : LargestHessianViscositySolution Ω (k^2) u := ⟨
    actual_viscosity_super_stable L Ω hΩ D U u μs _ (hμ.mono_left hLt) huC hDC huniform
      (.of_forall fun i=>(hUs i).1),
    actual_viscosity_sub_stable L Ω hΩ D U u μs _ (hμ.mono_left hLt) huC hDC huniform
      (.of_forall fun i=>(hUs i).2)⟩
  have hP0 : 0<u c := by
    obtain ⟨m,hm,hE⟩ := center_value_uniformly_positive hΩ hc R hR.le
      (fun x hx=>hRad x (subset_closure hx)) D U hDΩ hAll hUx (fun n x=>(hUbd n x).1) hConc
    exact hm.trans_le (ge_of_tendsto (hUlim c) (hE.filter_mono hLt))
  have hConcU : ConcaveOn ℝ Ω u :=
    concavity_survives_exhaustion L Ω hC D U u hConc (fun x _=>hUlim x) (fun x hx=> by
      have h := (hAll {x} isCompact_singleton (singleton_subset_iff.mpr hx)).filter_mono hLt
      exact h.mono fun n hn=>hn (mem_singleton x))
  have huP := positive_at_all_interior_of_positive_at_one hΩ u hConcU (fun x _=>(hUlimB x).1) hc hP0
  let V := Ω.indicator u
  have hV0 (x : E) (hx : x∉Ω) : V x=0 := indicator_of_notMem hx _
  have hVeq (x : E) (hx : x∈Ω) : V x=u x := indicator_of_mem hx _
  have hVb (x₀ : E) (hx₀ : x₀∈closure Ω) (hx₀n : x₀∉Ω) : ContinuousWithinAt V (closure Ω) x₀ := by
    obtain ⟨n,hn,hIn,hInC⟩ := inward_coordinate_support hΩ hC hc hx₀n
    obtain ⟨P⟩ := select_cap_parameters n x₀ c hn R hR (hIn c hc) (hRad x₀ hx₀)
    let s := inwardCoordinate n x₀
    let η := P.α*(1/2)
    let W := fun x=>P.boundConstant*(2*s x)^η
    have hsC : Continuous s := by
      change Continuous (fun x=>innerSL ℝ n (x-x₀))
      fun_prop
    have hη : 0<η := mul_pos P.hα.1 (by norm_num)
    have hW : Continuous W := continuous_const.mul
      (((continuous_const.mul hsC).rpow_const (fun _=>.inr hη.le)))
    have hs0 : s x₀=0 := by simp [s,inwardCoordinate]
    have hW0 : W x₀=0 := by simp [W,hs0,Real.zero_rpow hη.ne']
    have hb (y : E) (hy : y∈closure Ω) (hys : s y<P.s0) : V y≤W y := by
      by_cases hyΩ : y∈Ω
      · have hY : ∀ᶠ i in L,y∈D i :=
          ((hAll {y} isCompact_singleton (singleton_subset_iff.mpr hyΩ)).filter_mono hLt).mono
            fun i hi=>hi (mem_singleton y)
        have hCut : ∀ᶠ i in L, μs i≤P.lam :=
          (((hμ.mono_left hLt).eventually (Iio_mem_nhds P.hlam)).mono fun _ h=>h.le)
        have hBd : ∀ᶠ i in L,U i y≤W y := by
          filter_upwards [hY,hCut] with i hyD hMi
          exact subsolutions_explicit_cap_bound P hn (hD i).1 (hD i).2.2.2.1
            (fun z hz=>⟨hInC z (subset_closure ((hD i).2.2.2.2 hz)),
              hRad z (subset_closure ((hD i).2.2.2.2 hz))⟩)
            (μs i) hMi (U i) (hUcont i) (hUs i).2 (fun z _=>(hUbd i z).2) (hU0 i)
            y (subset_closure hyD) (hIn y hyΩ) hys
        rw [hVeq y hyΩ]
        exact le_of_tendsto (hUlim y) hBd
      · rw [hV0 y hyΩ]
        have hC0 : 0≤P.boundConstant := inv_nonneg.mpr
          (mul_nonneg (Real.rpow_nonneg P.hs0.le _) (Real.rpow_nonneg P.hw0.le _))
        exact mul_nonneg hC0 (Real.rpow_nonneg (mul_nonneg (by norm_num) (hInC y hy)) _)
    have hsmall : ∀ᶠ x in 𝓝[closure Ω] x₀,s x<P.s0 := by
      have hh : s x₀<P.s0 := by rw [hs0]; exact P.hs0
      exact (hsC.continuousAt.eventually (Iio_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
    have hUpper : ∀ᶠ x in 𝓝[closure Ω] x₀,V x≤W x :=
      ((show ∀ᶠ x in 𝓝[closure Ω] x₀,x∈closure Ω from self_mem_nhdsWithin).and hsmall).mono fun x hx=>hb x hx.1 hx.2
    have hNonneg : ∀ᶠ x in 𝓝[closure Ω] x₀,0≤V x := .of_forall fun x=>by
      by_cases hx : x∈Ω
      · rw [hVeq x hx]; exact (hUlimB x).1
      · rw [hV0 x hx]
    change Tendsto V (𝓝[closure Ω] x₀) (𝓝 (V x₀))
    rw [hV0 x₀ hx₀n]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hW0 ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hNonneg hUpper
  have hVC : ContinuousOn V (closure Ω) := by
    intro x hx
    by_cases hxΩ : x∈Ω
    · have hE : V =ᶠ[𝓝 x] u :=
        (show ∀ᶠ y in 𝓝 x,y∈Ω from hΩ.mem_nhds hxΩ).mono fun y hy=>hVeq y hy
      exact ((huC.continuousAt (hΩ.mem_nhds hxΩ)).congr hE.symm).continuousWithinAt
    · exact hVb x hx hxΩ
  have hVS : LargestHessianViscositySolution Ω (k^2) V := by
    constructor
    · intro x hx φ hφ ht
      have he : V =ᶠ[𝓝 x] u :=
        (show ∀ᶠ y in 𝓝 x,y∈Ω from hΩ.mem_nhds hx).mono fun y hy=>hVeq y hy
      rw [hVeq x hx]
      exact hSol.1 x hx φ hφ ⟨ht.1.trans (hVeq x hx),
        (ht.2.and he).mono fun y hy=>by rw [←hy.2]; exact hy.1⟩
    · intro x hx φ hφ ht
      have he : V =ᶠ[𝓝 x] u :=
        (show ∀ᶠ y in 𝓝 x,y∈Ω from hΩ.mem_nhds hx).mono fun y hy=>hVeq y hy
      rw [hVeq x hx]
      exact hSol.2 x hx φ hφ ⟨(hVeq x hx).symm.trans ht.1,
        (ht.2.and he).mono fun y hy=>by rw [←hy.2]; exact hy.1⟩
  refine ⟨V,hVC,fun x hx=>by rw [hVeq x hx]; exact huP x hx,?_,hVS⟩
  intro x hx
  exact hV0 x (by
    have hn : x∉interior Ω := hx.2
    rwa [hΩ.interior_eq] at hn)

set_option maxHeartbeats 900000 in
theorem critical_dirichlet_mode_iff_interior_circumcenter
    (hBGI : StrictBGIExistence E) (hDim : 2≤Module.finrank ℝ E)
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hN : Ω.Nonempty)
    (hK : IsCompact (closure Ω)) (c : E)
    (hMin : ∀ y,enclosingRadiusAt (closure Ω) c≤enclosingRadiusAt (closure Ω) y) :
    (∃ u, IsCriticalDirichletMode Ω c u) ↔ c∈Ω := by
  constructor
  · rintro ⟨u,hC',hP,hZero,hS⟩
    exact critical_positive_zero_boundary_trace_requires_interior_center Ω hΩ hC hN hK c hMin u
      ((hC'.mono subset_closure).lowerSemicontinuousOn) hP
      (fun x hx=>⟨hC' x hx.1,hZero x hx⟩) hS.1
  · intro hc
    exact critical_dirichlet_mode_exists_of_interior_circumcenter hBGI hDim Ω hΩ hC hK c hc hMin

#print axioms critical_dirichlet_mode_exists_of_interior_circumcenter
#print axioms critical_dirichlet_mode_iff_interior_circumcenter
end
end Circumradius
