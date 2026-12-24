import LiebActualNormalizedSlaterColumn

/-! The literal positive-mass Harriman determinant and differentiated
columns are strongly continuous when the scalar marginal representative
and its derivative converge strongly. All common mass/rate bounds are
derived from these actual assumptions; they are not additional hypotheses. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_positive_mass_common_lower
    (m : ℕ→ℝ) (m0 : ℝ) (hm : ∀ n,0<m n) (hm0 : 0<m0)
    (hT : Tendsto m atTop (𝓝 m0)) : ∃ c>0,c≤m0 ∧ ∀ n,c≤m n := by
  have hEv : ∀ᶠ n in atTop,m0/2<m n :=
    hT.eventually (Ioi_mem_nhds (by linarith only [hm0]))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hEv
  have hF (k : ℕ) : ∃ c>0,c≤m0/2 ∧ ∀ n<k,c≤m n := by
    induction k with
    | zero => exact ⟨m0/2,by positivity,le_rfl,fun n hn=>False.elim (Nat.not_lt_zero _ hn)⟩
    | succ k ih =>
      obtain ⟨c,hc,hc0,hc1⟩ := ih
      refine ⟨min c (m k),lt_min hc (hm k),(min_le_left _ _).trans hc0,?_⟩
      intro n hn
      by_cases he:n=k
      · subst n; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hc1 n (by omega))
  obtain ⟨c,hc,hc0,hc1⟩ := hF N
  refine ⟨c,hc,by linarith only [hc0,hm0],?_⟩
  intro n
  by_cases hn:n<N
  · exact hc1 n hn
  · exact hc0.trans (hN n (by omega)).le

theorem actual_uniform_limit_family_bound
    (F : ℕ→ℝ→ℝ) (f : ℝ→ℝ)
    (hB : ∀ n,∃ K≥0,∀ t,|F n t|≤K)
    (hB0 : ∃ K≥0,∀ t,|f t|≤K)
    (hT : ∀ ε>0,∀ᶠ n in atTop,∀ t,|F n t-f t|<ε) :
    ∃ K≥0,(∀ t,|f t|≤K) ∧ (∀ n t,|F n t|≤K) := by
  obtain ⟨K0,hK0,h0⟩ := hB0
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hT 1 (by norm_num))
  have hF (k : ℕ) : ∃ K≥0,K0+1≤K ∧ ∀ n<k,∀ t,|F n t|≤K := by
    induction k with
    | zero => exact ⟨K0+1,by linarith,le_rfl,fun n hn=>False.elim (Nat.not_lt_zero _ hn)⟩
    | succ k ih =>
      obtain ⟨K,hK,hK',hK''⟩ := ih
      obtain ⟨K1,hK1,h1⟩ := hB k
      refine ⟨max K K1,hK.trans (le_max_left _ _),hK'.trans (le_max_left _ _),?_⟩
      intro n hn t
      by_cases he:n=k
      · subst n; exact (h1 t).trans (le_max_right _ _)
      · exact (hK'' n (by omega) t).trans (le_max_left _ _)
  obtain ⟨K,hK,hK',hK''⟩ := hF N
  refine ⟨K,hK,fun t=>(h0 t).trans (by linarith),?_⟩
  intro n t
  by_cases hn:n<N
  · exact hK'' n hn t
  · have h := abs_add_le (F n t-f t) (f t)
    rw [sub_add_cancel] at h
    have h' := hN n (by omega) t
    linarith only [h,h',h0 t,hK']

theorem actual_Harriman_positive_mass_bounds_and_limits
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hD : ∀ n t,HasDerivAt (a n) (da n t) t) (hD0 : ∀ t,HasDerivAt a0 (da0 t) t)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,(da n t-da0 t)^2) atTop (𝓝 0))
    (m : ℕ→ℝ) (m0 : ℝ) (hm : ∀ n,0<m n) (hm0 : 0<m0)
    (hMass : ∀ n,(∫ t,(a n t)^2)=m n) (hMass0 : (∫ t,(a0 t)^2)=m0) :
    ∃ c K : ℝ, 0<c ∧ 0≤K ∧ c≤m0 ∧ (∀ n,c≤m n) ∧
      (∀ t,|(a0 t)^2/m0|≤K) ∧ (∀ n t,|(a n t)^2/m n|≤K) ∧
      Tendsto m atTop (𝓝 m0) ∧
      (∀ t,Tendsto (fun n=>harrimanCDF (a n) (m n) t) atTop (𝓝 (harrimanCDF a0 m0 t))) ∧
      (∀ t,Tendsto (fun n=>(a n t)^2/m n) atTop (𝓝 ((a0 t)^2/m0))) := by
  have hmT := actual_Harriman_marginal_mass_continuity a a0 ha ha0 hS
  simp_rw [hMass,hMass0] at hmT
  obtain ⟨c,hc,hc0,hcn⟩ := actual_positive_mass_common_lower m m0 hm hm0 hmT
  have hC := actual_Harriman_CDF_uniform_continuity a a0 ha ha0 hS m m0 hm hm0 hMass hMass0
  have hR := actual_Harriman_CDF_derivative_uniform_continuity a da a0 da0 ha ha0 hd hd0 hD hD0 hS hSd m m0 hm hm0 hMass hMass0
  have hBound (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m)
      (ha : MemLp a 2) (hd : MemLp da 2) (hD : ∀ t,HasDerivAt a (da t) t) :
      ∃ K≥0,∀ t,|(a t)^2/m|≤K := by
    obtain ⟨M,hM,hMb⟩ := actual_Harriman_marginal_uniform_bound a da ha hd hD
    refine ⟨M^2/m,by positivity,fun t=>?_⟩
    rw [abs_of_nonneg (by positivity : 0≤(a t)^2/m)]
    apply div_le_div_of_nonneg_right _ hm.le
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (hMb t)
  obtain ⟨K,hK,hR0,hRn⟩ := actual_uniform_limit_family_bound (fun n t=>(a n t)^2/m n)
    (fun t=>(a0 t)^2/m0) (fun n=>hBound (a n) (da n) (m n) (hm n) (ha n) (hd n) (hD n))
    (hBound a0 da0 m0 hm0 ha0 hd0 hD0) hR
  refine ⟨c,K,hc,hK,hc0,hcn,hR0,hRn,hmT,?_,?_⟩
  · intro t
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hC ε hε)
    exact ⟨N,fun n hn=>by simpa only [Real.dist_eq] using hN n hn t⟩
  · intro t
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hR ε hε)
    exact ⟨N,fun n hn=>by simpa only [Real.dist_eq] using hN n hn t⟩

#print axioms actual_positive_mass_common_lower
#print axioms actual_uniform_limit_family_bound
#print axioms actual_Harriman_positive_mass_bounds_and_limits
end
end LiebFiniteSpinSewing
