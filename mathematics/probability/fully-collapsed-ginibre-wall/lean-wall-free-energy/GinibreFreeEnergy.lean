import GinibreScalarLimit
import GinibreLogProb

open Matrix MeasureTheory Set Filter
open scoped Topology BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace GinibreWall

theorem fullGram_posDef (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    (wallGramExp n n a).PosDef := by
  rw [wallGramExp_split n hn a 1 ha zero_le_one]
  exact (trueGramInt_posDef n hn a 1 ((Real.sqrt_nonneg 2).trans ha) le_rfl).add_posSemidef
    (trueGramTail_psd n hn a 1 ha zero_le_one)

theorem fullGram_det_ne_zero (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    (wallGramExp n n a).det ≠ 0 := by
  let hp := fullGram_posDef n hn a ha
  rw [hp.isHermitian.det_eq_prod_eigenvalues,Finset.prod_ne_zero_iff]
  intro i hi hz
  exact (hp.eigenvalues_pos i).ne' (congrArg Complex.re hz)

noncomputable def realTraceMap {ι : Type*} [DecidableEq ι] [Fintype ι] :
    Matrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((∑ i : ι, matrixEntry i i :
    Matrix ι ι ℂ →L[ℂ] ℂ).restrictScalars ℝ)

theorem realTraceMap_apply {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι ℂ) : realTraceMap A = A.trace.re := by
  unfold realTraceMap Matrix.trace
  change ((∑ i : ι, matrixEntry i i : Matrix ι ι ℂ →L[ℂ] ℂ) A).re = _
  simp only [ContinuousLinearMap.sum_apply]
  rfl

theorem trueGramTail_trace_bound (n : ℕ) (hn : 0 < n) (a L : ℝ)
    (ha : Real.sqrt 2 ≤ a) (hL : 0 ≤ L) :
    (trueGramTail n a L).trace.re ≤ (n:ℝ) * criticalTail L := by
  have hf := (wholeGramIntegrand_integrable n hn a ha).mono_set (Ioi_subset_Ioi hL)
  unfold trueGramTail criticalTail
  rw [← realTraceMap_apply, ← realTraceMap.integral_comp_comm hf, ← integral_const_mul]
  apply integral_mono_ae (realTraceMap.integrable_comp hf)
    ((criticalSeries_integrable.mono_set (Ioi_subset_Ioi hL)).const_mul (n:ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change realTraceMap (wholeGramIntegrand n a u) ≤ _
  rw [realTraceMap_apply, wholeGramIntegrand, Matrix.trace_smul, smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← diskExpMoment_real_critical]
  have hu0 : 0 ≤ u := (hL.trans hu.le)
  let R := Real.exp (-2*a*u-u^2/n)
  let S := Real.exp (-(2*Real.sqrt 2*u))
  let X := (poly n (coeff u)).conjTranspose * poly n (coeff u)
  have hX : X.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hs : R ≤ S := by
    apply Real.exp_le_exp.mpr
    have h1 : 2*Real.sqrt 2*u ≤ 2*a*u := by gcongr
    have h2 : 0 ≤ u^2/(n:ℝ) := by positivity
    linarith
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have htr := (div_le_iff₀ hnr).mp (trace_exp_gram_le_disk_exp n hn u)
  have ht : 0 ≤ X.trace.re := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ => hX.eigenvalues_nonneg i)
  change R * X.trace.re ≤ (n:ℝ) * (S * (diskExpMoment u).re)
  calc
    _ ≤ S * X.trace.re := mul_le_mul_of_nonneg_right hs ht
    _ ≤ S * ((diskExpMoment u).re * n) := mul_le_mul_of_nonneg_left htr (Real.exp_nonneg _)
    _ = _ := by ring

theorem fullGram_log_truncation (n : ℕ) (hn : 0 < n) (a L : ℝ)
    (ha : Real.sqrt 2 ≤ a) (hL : 1 ≤ L) :
    |Real.log ‖(wallGramExp n n a).det‖ / (n:ℝ) -
      Real.log ‖(trueGramInt n a L).det‖ / (n:ℝ)| ≤ (lowerGramConstant a)⁻¹ * criticalTail L := by
  let X := trueGramInt n a L
  let H := trueGramTail n a L
  have ha0 := (Real.sqrt_nonneg 2).trans ha
  have hL0 := zero_le_one.trans hL
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp := logDet_add_bounds X H (trueGramInt_hermitian n a L) (trueGramTail_psd n hn a L ha hL0)
    (lowerGramConstant a) (Real.exp_pos _) (trueGramInt_eigenvalue_lower n hn a L ha0 hL)
  rw [wallGramExp_split n hn a L ha hL0, ← sub_div]
  change |(Real.log ‖(X+H).det‖ - Real.log ‖X.det‖) / (n:ℝ)| ≤ _
  rw [abs_of_nonneg (div_nonneg hp.1 hn0.le)]
  have hT : H.trace.re ≤ (n:ℝ)*criticalTail L :=
    trueGramTail_trace_bound n hn a L ha hL0
  have hC : 0 ≤ (lowerGramConstant a)⁻¹ := by unfold lowerGramConstant; positivity
  calc
    _ ≤ ((lowerGramConstant a)⁻¹ * H.trace.re) / n := div_le_div_of_nonneg_right hp.2 hn0.le
    _ ≤ (lowerGramConstant a)⁻¹ * ((n:ℝ) * criticalTail L) / n := by
      apply div_le_div_of_nonneg_right _ hn0.le
      apply mul_le_mul_of_nonneg_left _ hC
      exact hT
    _ = _ := by field_simp

theorem actual_full_logdet_limit (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    Tendsto (fun n : ℕ => Real.log ‖(wallGramExp n n a).det‖ / (n:ℝ)) atTop
      (𝓝 (-(∫ t in (0:ℝ)..1, Real.log (a+Real.sqrt (a^2-2*t))))) := by
  let A : ℕ → ℝ := fun n => Real.log ‖(wallGramExp n n a).det‖/(n:ℝ)
  let B : ℝ → ℕ → ℝ := fun L n => Real.log ‖(trueGramInt n a L).det‖/(n:ℝ)
  let C : ℝ → ℝ := fun L => (diskMean (fun t θ => (Real.log (trueDiskRealGram a L t θ):ℂ))).re
  let D : ℝ := -(∫ t in (0:ℝ)..1, Real.log (a+Real.sqrt (a^2-2*t)))
  let E := fun L => (lowerGramConstant a)⁻¹ * criticalTail L
  have hC : Tendsto C atTop (𝓝 D) := by
    have he := (Complex.continuous_re.tendsto _).comp (diskLog_limit_infinite a ha)
    change Tendsto C atTop (𝓝 (diskMean (fun t θ => (Real.log (trueDiskInfiniteScalar a t θ):ℂ))).re) at he
    rw [disk_log_infinite_printed_integral a ha,Complex.neg_re,Complex.ofReal_re] at he
    exact he
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using criticalTail_tendsto.const_mul (lowerGramConstant a)⁻¹
  change Tendsto A atTop (𝓝 D)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε/3 := by positivity
  have hc := Metric.tendsto_nhds.mp hC (ε/3) hε3
  have he := hE.eventually (gt_mem_nhds hε3)
  obtain ⟨L,hL,hcL,heL⟩ := ((eventually_ge_atTop (1:ℝ)).and (hc.and he)).exists
  have hb := Metric.tendsto_nhds.mp (finite_logDet_limit a L ((Real.sqrt_nonneg 2).trans ha) hL) _ hε3
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hAB : |A n - B L n| ≤ E L := fullGram_log_truncation n (by omega) a L ha hL
  change dist (B L n) (C L) < _ at hn
  rw [Real.dist_eq] at hcL hn ⊢
  calc
    _ ≤ |A n - B L n|+|B L n-C L|+|C L-D| := by
      rw [show A n-D = (A n-B L n+(B L n-C L))+(C L-D) by ring]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ < ε := by linarith

/-- Literal Eq.(1), including the critical wall a=√2. The probability is
the actual Ginibre multidimensional density ratio, not an abstract Gram proxy.
The displayed normalized limit is precisely the remainder divided by N. -/
theorem ginibre_wall_free_energy_eq1 (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    Tendsto (fun n : ℕ =>
      (Real.log (actualProbability n a) + (n:ℝ)^2 * (a^2+Real.log 2/2) +
        ((n:ℝ)/2)*Real.log n) / (n:ℝ)) atTop
      (𝓝 (Real.log (2/Real.pi)/2 -
        ∫ t in (0:ℝ)..1, Real.log (a+Real.sqrt (a^2-2*t)))) := by
  have h := (actual_full_logdet_limit a ha).const_add (Real.log (2/Real.pi)/2)
  rw [← sub_eq_add_neg] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  symm
  exact actual_log_probability n (by omega) a (fullGram_det_ne_zero n (by omega) a ha)


open scoped Asymptotics in
theorem ginibre_wall_free_energy_remainder (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    (fun n : ℕ =>
      Real.log (actualProbability n a) -
        (-(n:ℝ)^2*(a^2+Real.log 2/2) - ((n:ℝ)/2)*Real.log n +
          (n:ℝ)*(Real.log (2/Real.pi)/2 -
            ∫ t in (0:ℝ)..1, Real.log (a+Real.sqrt (a^2-2*t))))) =o[atTop]
      (fun n : ℕ => (n:ℝ)) := by
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn hz
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (hp.ne' hz).elim
  · let B := Real.log (2/Real.pi)/2 - ∫ t in (0:ℝ)..1, Real.log (a+Real.sqrt (a^2-2*t))
    have h := (ginibre_wall_free_energy_eq1 a ha).sub_const B
    change Tendsto _ atTop (𝓝 (B-B)) at h
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    change _ - B = (Real.log (actualProbability n a) -
      (-(n:ℝ)^2*(a^2+Real.log 2/2) - ((n:ℝ)/2)*Real.log n + (n:ℝ)*B)) / n
    field_simp
    ring

#print axioms actual_full_logdet_limit
#print axioms ginibre_wall_free_energy_eq1
#print axioms ginibre_wall_free_energy_remainder
end GinibreWall
