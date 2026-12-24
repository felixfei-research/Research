import LiebActualFiniteChamberGluing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Construct the actual one-dimensional AC representative from strong
Sobolev approximation. No pointwise representative premise on the
target function is needed: the function and derivative converge in L²,
the AC sup estimate makes approximants uniformly Cauchy, and the
resulting continuous representative is identified a.e. by a true L²
subsequence. The interval FTC passes through the L² derivative limit. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1800000
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

theorem actual_classical_derivative_interval_representation
    (a da : ℝ→ℝ) (hd : MemLp da 2) (hD : ∀ t,HasDerivAt a (da t) t) :
    HasACIntervalRepresentation a da := by
  intro s t hst
  letI : IsFiniteMeasure (volume.restrict (Icc s t)) := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hi : IntegrableOn da (Icc s t) := (hd.restrict (Icc s t)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI : IntervalIntegrable da volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hi.mono_set Ioc_subset_Icc_self)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hD x) hI
  rw [intervalIntegral.integral_of_le hst,←integral_Icc_eq_integral_Ioc] at h
  exact h.symm

theorem actual_AC_approximants_uniform_cauchy
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hRep : ∀ n,HasACIntervalRepresentation (a n) (da n))
    (hS : Tendsto (fun n=>∫ z,(a n z-a0 z)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,(da n z-da0 z)^2) atTop (𝓝 0)) :
    ∀ ε>0,∃ N : ℕ,∀ m≥N,∀ n≥N,∀ t,|a m t-a n t|<ε := by
  let A (n : ℕ) := (ha n).toLp (a n)
  let DA (n : ℕ) := (hd n).toLp (da n)
  let v := ha0.toLp a0
  let dv := hd0.toLp da0
  have hT : Tendsto A atTop (𝓝 v) := actual_toLp_strong_from_squared_integral volume a a0 ha ha0
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS)
  have hTd : Tendsto DA atTop (𝓝 dv) := actual_toLp_strong_from_squared_integral volume da da0 hd hd0
    (by simpa only [Real.norm_eq_abs,sq_abs] using hSd)
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hT (ε/5) (by positivity)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hTd (ε/5) (by positivity)
  refine ⟨max N M,fun m hm n hn t=>?_⟩
  have hB := actual_AC_L2_marginal_sup (fun t=>a m t-a n t) (fun t=>da m t-da n t)
    ((ha m).sub (ha n)) ((hd m).sub (hd n))
    (actual_AC_interval_representation_sub (a m) (da m) (a n) (da n) (hd m) (hd n) (hRep m) (hRep n)) t
  have he (i j : ℕ) : Real.sqrt (∫ z,(a i z-a j z)^2)=‖A i-A j‖ := by
    have h := actual_toLp_squared_difference volume (a i) (a j) (ha i) (ha j)
    simp only [Real.norm_eq_abs,sq_abs] at h
    change ‖A i-A j‖^2=(∫ z,(a i z-a j z)^2) at h
    rw [←h,Real.sqrt_sq (norm_nonneg _)]
  have hed (i j : ℕ) : Real.sqrt (∫ z,(da i z-da j z)^2)=‖DA i-DA j‖ := by
    have h := actual_toLp_squared_difference volume (da i) (da j) (hd i) (hd j)
    simp only [Real.norm_eq_abs,sq_abs] at h
    change ‖DA i-DA j‖^2=(∫ z,(da i z-da j z)^2) at h
    rw [←h,Real.sqrt_sq (norm_nonneg _)]
  rw [he,hed] at hB
  have h1 := hN m ((le_max_left N M).trans hm)
  have h2 := hN n ((le_max_left N M).trans hn)
  have h3 := hM m ((le_max_right N M).trans hm)
  have h4 := hM n ((le_max_right N M).trans hn)
  rw [dist_eq_norm] at h1 h2 h3 h4
  have hA := norm_sub_le (A m-v) (A n-v)
  have hDA := norm_sub_le (DA m-dv) (DA n-dv)
  rw [sub_sub_sub_cancel_right] at hA hDA
  linarith only [hB,hA,hDA,h1,h2,h3,h4,hε]

theorem actual_AC_representative_from_strong_approximants
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hRep : ∀ n,HasACIntervalRepresentation (a n) (da n))
    (hS : Tendsto (fun n=>∫ z,(a n z-a0 z)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,(da n z-da0 z)^2) atTop (𝓝 0)) :
    ∃ A : ℝ→ℝ, A=ᵐ[volume] a0 ∧ Continuous A ∧ MemLp A 2 ∧
      HasACIntervalRepresentation A da0 ∧
      (∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-A t|<ε) := by
  have hU := actual_AC_approximants_uniform_cauchy a da a0 da0 ha ha0 hd hd0 hRep hS hSd
  have hC (t : ℝ) : CauchySeq (fun n=>a n t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hU ε hε
    exact ⟨N,fun m hm n hn=>by simpa only [Real.dist_eq] using hN m hm n hn t⟩
  choose A hA using fun t=>cauchySeq_tendsto_of_complete (hC t)
  have hUni : ∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-A t|<ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hU (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn t
    have hL : Tendsto (fun m=>|a n t-a m t|) atTop (𝓝 |a n t-A t|) :=
      ((tendsto_const_nhds (x:=a n t)).sub (hA t)).abs
    have he : ∀ᶠ m in atTop,|a n t-a m t|≤ε/2 := by
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (hN n hn m hm t).le
    exact (le_of_tendsto hL he).trans_lt (by linarith)
  have hIntegral (s t : ℝ) (hst : s≤t) :
      Tendsto (fun n=>∫ z in Icc s t,da n z) atTop (𝓝 (∫ z in Icc s t,da0 z)) := by
    letI : IsFiniteMeasure (volume.restrict (Icc s t)) := isFiniteMeasure_restrict.mpr (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hI (n) := ((hd n).restrict (Icc s t)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have hI0 := (hd0.restrict (Icc s t)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have hBound (n) : |(∫ z in Icc s t,da n z)-(∫ z in Icc s t,da0 z)|≤
        Real.sqrt (∫ z,(da n z-da0 z)^2)*Real.sqrt (t-s) := by
      rw [←integral_sub (hI n) hI0]
      have h := norm_integral_le_integral_norm (μ:=volume.restrict (Icc s t)) (fun z=>da n z-da0 z)
      simp only [Real.norm_eq_abs] at h
      exact h.trans (actual_L2_abs_integral_Icc (fun z=>da n z-da0 z) ((hd n).sub hd0) s t hst)
    have hS' : Tendsto (fun n=>Real.sqrt (∫ z,(da n z-da0 z)^2)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hSd
    have hUp : Tendsto (fun n=>Real.sqrt (∫ z,(da n z-da0 z)^2)*Real.sqrt (t-s)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hS'.mul (tendsto_const_nhds (x:=Real.sqrt (t-s)))
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hUp.eventually (Iio_mem_nhds hε))
    exact ⟨N,fun n hn=>by rw [Real.dist_eq]; exact (hBound n).trans_lt (hN n hn)⟩
  have hRepA : HasACIntervalRepresentation A da0 := by
    intro s t hst
    have h1 := (hA t).sub (hA s)
    have h2 := hIntegral s t hst
    have he : (fun n=>a n t-a n s)=(fun n=>∫ z in Icc s t,da n z) := funext fun n=>hRep n s t hst
    rw [he] at h1
    exact tendsto_nhds_unique h1 h2
  let aL (n : ℕ) := (ha n).toLp (a n)
  let aL0 := ha0.toLp a0
  have hLp : Tendsto aL atTop (𝓝 aL0) :=
    actual_toLp_strong_from_squared_integral volume a a0 ha ha0
      (by simpa only [Real.norm_eq_abs,sq_abs] using hS)
  obtain ⟨ns,hns,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have he : ∀ᵐ t ∂volume,∀ n,aL n t=a n t :=
    ae_all_iff.mpr fun n=>(ha n).coeFn_toLp
  have hEq : A=ᵐ[volume] a0 := by
    filter_upwards [hAe,he,ha0.coeFn_toLp] with t ht he' h0
    change Tendsto (fun i=>aL (ns i) t) atTop (𝓝 (aL0 t)) at ht
    have h0' : aL0 t=a0 t := h0
    simp only [he',h0'] at ht
    exact tendsto_nhds_unique ((hA t).comp hns.tendsto_atTop) ht
  exact ⟨A,hEq,actual_AC_interval_representation_continuous A da0 hd0 hRepA,(memLp_congr_ae hEq).mpr ha0,hRepA,hUni⟩

#print axioms actual_classical_derivative_interval_representation
#print axioms actual_AC_approximants_uniform_cauchy
#print axioms actual_AC_representative_from_strong_approximants
end
end LiebFiniteSpinSewing
