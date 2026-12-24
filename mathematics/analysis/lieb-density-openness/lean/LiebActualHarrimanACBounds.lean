import LiebActualHarrimanACMarginal

/-! The same positive-mass hypotheses and normalized phase bounds now
follow from genuine interval representatives, with an a.e. weak derivative
rather than an everywhere classical derivative. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_AC_interval_representation_continuous
    (a da : ℝ→ℝ) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da) :
    Continuous a := by
  let D := Real.sqrt (∫ z,(da z)^2)
  have hD : 0≤D := Real.sqrt_nonneg _
  have hInc (s t : ℝ) : |a t-a s|≤D*Real.sqrt |t-s| := by
    by_cases h:s≤t
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact actual_AC_abs_increment a da hd hRep s t h
    · rw [abs_sub_comm (a t),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),neg_sub]
      exact actual_AC_abs_increment a da hd hRep t s (le_of_not_ge h)
  apply Metric.continuous_iff.mpr
  intro t ε hε
  let δ := ε/(D+1)
  have hδ : 0<δ := div_pos hε (by linarith)
  refine ⟨δ^2,by positivity,?_⟩
  intro s hs
  rw [Real.dist_eq] at hs ⊢
  have hsq : Real.sqrt |s-t|<δ := by
    have h := Real.sqrt_lt_sqrt (abs_nonneg _) hs
    rwa [Real.sqrt_sq hδ.le] at h
  have hB := hInc t s
  have hL : D*δ<ε := by
    have he : (D+1)*δ=ε := by
      unfold δ
      field_simp [show D+1≠0 by linarith]
    nlinarith only [he,hδ]
  exact hB.trans_lt ((mul_le_mul_of_nonneg_left hsq.le hD).trans_lt hL)

theorem actual_Harriman_AC_positive_mass_bounds_and_limits
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hRep : ∀ n,HasACIntervalRepresentation (a n) (da n)) (hRep0 : HasACIntervalRepresentation a0 da0)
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
  let M := Real.sqrt (∫ z,(a0 z)^2)+Real.sqrt (∫ z,(da0 z)^2)
  have hM : 0≤M := by unfold M; positivity
  have hR := actual_Harriman_normalized_square_uniform_limit a a0 m m0 M hm hm0 hM
    (actual_AC_L2_marginal_sup a0 da0 ha0 hd0 hRep0) hmT
    (actual_Harriman_AC_uniform_difference a da a0 da0 ha ha0 hd hd0 hRep hRep0 hS hSd)
  have hBound (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m)
      (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da) :
      ∃ K≥0,∀ t,|(a t)^2/m|≤K := by
    let M := Real.sqrt (∫ z,(a z)^2)+Real.sqrt (∫ z,(da z)^2)
    have hM : 0≤M := by unfold M; positivity
    have hMb := actual_AC_L2_marginal_sup a da ha hd hRep
    refine ⟨M^2/m,by positivity,fun t=>?_⟩
    rw [abs_of_nonneg (by positivity : 0≤(a t)^2/m)]
    apply div_le_div_of_nonneg_right _ hm.le
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (hMb t)
  obtain ⟨K,hK,hR0,hRn⟩ := actual_uniform_limit_family_bound (fun n t=>(a n t)^2/m n)
    (fun t=>(a0 t)^2/m0) (fun n=>hBound (a n) (da n) (m n) (hm n) (ha n) (hd n) (hRep n))
    (hBound a0 da0 m0 hm0 ha0 hd0 hRep0) hR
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

#print axioms actual_AC_interval_representation_continuous
#print axioms actual_Harriman_AC_positive_mass_bounds_and_limits
end
end LiebFiniteSpinSewing
