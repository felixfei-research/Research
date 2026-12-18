import IRWDefectBudget
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace IRWHarmonic

structure KilledEstimates (μ : Measure ℝ) [IsFiniteMeasure μ]
    (H h : State→ℝ) (d : ℕ→ℝ) : Prop where
  measH : Measurable H
  meash : Measurable h
  nonnegH : ∀ z,0≤H z
  growthH : ∃ C≥0,∀ z,H z≤C*rootRadius z
  growthh : ∃ C≥0,∀ z,|h z|≤C*rootRadius z
  normDiff : ∀ δ>0,∃ R≥1,∀ z∉ball R,|H z-h z|≤δ*rootRadius z
  finiteVariance : Integrable (fun x : ℝ=>x^2) μ
  rootRadiusMoment : ∀ z, ∃ C≥0,∀ n,
    Integrable rootRadius (killedStep μ n z) ∧ (∫ v,rootRadius v ∂killedStep μ n z)≤C
  freeBox : ∀ R≥1, ∃ C≥0,∀ z j,
    (killedStep μ j z).real (ball R)≤C/((j:ℝ)+1)^2
  killedBox : ∃ C≥0,∀ z R,1≤R→∀ j,
    (killedStep μ j z).real (ball R)≤C*(1+rootRadius z)*occupationWeight R j
  dNonnegative : ∀ i,0≤d i
  dSummable : Summable (bandWeight d)
  compactDefect : ∀ R≥1,∃ C≥0,∀ v∈ball R,|defect μ H v|≤C
  bandDefect : ∀ (i : ℕ) (v : State), ((2:ℝ)^i < radius v) → (radius v≤bandR i) →
    |defect μ H v|≤d i

namespace KilledEstimates
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {H h : State→ℝ} {d : ℕ→ℝ}
  (hA : KilledEstimates μ H h d)
include hA

theorem profile_integrable (z : State) (n : ℕ) : Integrable H (killedStep μ n z) := by
  obtain ⟨C,_,hC⟩ := hA.growthH
  obtain ⟨_,_,hM⟩ := hA.rootRadiusMoment z
  exact ((hM n).1.const_mul C).mono' hA.measH.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v=>by simpa [Real.norm_eq_abs,abs_of_nonneg (hA.nonnegH _)] using hC v))

theorem comparison_integrable (z : State) (n : ℕ) : Integrable h (killedStep μ n z) := by
  obtain ⟨C,_,hC⟩ := hA.growthh
  obtain ⟨_,_,hM⟩ := hA.rootRadiusMoment z
  exact ((hM n).1.const_mul C).mono' hA.meash.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v=>by simpa [Real.norm_eq_abs] using hC v))

theorem defect_integrable (z : State) (n : ℕ) : Integrable (defect μ H) (killedStep μ n z) := by
  have hh := hA.profile_integrable z (n+1)
  rw [killed_step_other_side] at hh
  exact hh.integral_comp.sub (hA.profile_integrable z n)

theorem finite_absolute_defect (m : ℕ) :
    ∃ A B : ℝ,0≤A ∧ 0≤B ∧
      ∀ z N,(∑ j∈Finset.range N,∫ v,|defect μ H v| ∂killedStep μ j z)
        ≤ A+B*(1+rootRadius z)*tailWeight d m := by
  have hR : (1:ℝ)≤2^m := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  obtain ⟨C,hC,hL⟩ := hA.compactDefect (2^m) hR
  obtain ⟨L,hL0,hFree⟩ := hA.freeBox (2^m) hR
  obtain ⟨K,hK,hKilled⟩ := hA.killedBox
  refine ⟨C*(2*L),5*K,by positivity,by positivity,?_⟩
  intro z N
  have hI : Integrable (defect μ H) (occupationMeasure μ z N) :=
    integrable_finset_sum_measure.2 (fun n _=>hA.defect_integrable z n)
  have H₁ := dyadic_integral_bound (occupationMeasure μ z N) (defect μ H) hI
    hA.dNonnegative hA.dSummable m hC (by positivity : 0≤2*L)
    (by have := root_radius_ge_one z; positivity : 0≤5*(K*(1+rootRadius z)))
    hL hA.bandDefect (free_box_budget μ hL0 hFree z N)
    (fun i=>occupation_box μ (by have := root_radius_ge_one z; positivity)
      (bandR_one i) (hKilled z _ (bandR_one i)) N)
  unfold occupationMeasure at H₁
  rw [integral_finset_sum_measure (fun n _=> (hA.defect_integrable z n).abs)] at H₁
  exact H₁.trans_eq (by ring)

theorem defect_absolute_summable (z : State) :
    Summable (fun n=>∫ v,|defect μ H v| ∂killedStep μ n z) := by
  obtain ⟨A,B,_,_,hB⟩ := hA.finite_absolute_defect 0
  exact summable_of_sum_range_le (fun _=>integral_nonneg fun _=>abs_nonneg _) (hB z)

theorem expected_defect_summable (z : State) :
    Summable (fun n=>expect μ (defect μ H) n z) :=
  (hA.defect_absolute_summable z).of_norm_bounded fun i=>by
    unfold expect
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (defect μ H)

noncomputable def V (μ : Measure ℝ) [IsFiniteMeasure μ] (H : State→ℝ) (z : State) : ℝ :=
  H z+ ∑' n,expect μ (defect μ H) n z

theorem expected_profile_limit (z : State) :
    Tendsto (fun n=>expect μ H n z) atTop (𝓝 (V μ H z)) := by
  have ht (n : ℕ) : expect μ H n z = H z+∑ j∈Finset.range n,expect μ (defect μ H) j z := by
    induction n with
    | zero => simp [expect_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have H₁ := expect_defect μ H n z (hA.profile_integrable z)
      linarith
  simpa only [ht,V] using (hA.expected_defect_summable z).hasSum.tendsto_sum_nat.const_add (H z)

theorem V_is_measurable : Measurable (V μ H) :=
  measurable_of_tendsto_metrizable (expect_measurable μ hA.measH)
    (tendsto_pi_nhds.2 hA.expected_profile_limit)

theorem V_nonnegative (z : State) : 0≤V μ H z :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (hA.expected_profile_limit z)
     (fun n=>integral_nonneg hA.nonnegH)

theorem uniform_abs_deviation (δ : ℝ) (hδ : 0<δ) :
    ∃ A≥0,∀ z,|V μ H z-H z|≤A+δ*(1+rootRadius z) := by
  -- Use one common killed-box coefficient K for all cutoff scales.
  obtain ⟨K,hK,hKilled⟩ := hA.killedBox
  have hTail : Tendsto (fun m=>5*K*tailWeight d m) atTop (𝓝 0) := by
    simpa using (tail_weight_zero hA.dSummable).const_mul (5*K)
  obtain ⟨m,hm⟩ := Filter.Eventually.exists (hTail.eventually_lt_const hδ)
  have hR : (1:ℝ)≤2^m := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  obtain ⟨C,hC,hL⟩ := hA.compactDefect (2^m) hR
  obtain ⟨L,hL0,hFree⟩ := hA.freeBox (2^m) hR
  refine ⟨C*(2*L),by positivity,?_⟩
  intro z
  have hN (N : ℕ) : (∑ j∈Finset.range N,∫ v,|defect μ H v| ∂killedStep μ j z)
      ≤ C*(2*L)+δ*(1+rootRadius z) := by
    have hI : Integrable (defect μ H) (occupationMeasure μ z N) :=
      integrable_finset_sum_measure.2 (fun n _=>hA.defect_integrable z n)
    have hzR := root_radius_ge_one z
    have H₁ := dyadic_integral_bound (occupationMeasure μ z N) (defect μ H) hI
      hA.dNonnegative hA.dSummable m hC (by positivity : 0≤2*L)
      (by positivity : 0≤5*(K*(1+rootRadius z)))
      hL hA.bandDefect (free_box_budget μ hL0 hFree z N)
      (fun i=>occupation_box μ (by positivity) (bandR_one i) (hKilled z _ (bandR_one i)) N)
    unfold occupationMeasure at H₁
    rw [integral_finset_sum_measure (fun n _=> (hA.defect_integrable z n).abs)] at H₁
    exact H₁.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) (show 0≤1+rootRadius z by linarith)])
  rw [V,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ((hA.expected_defect_summable z).norm)).trans ?_
  refine (Summable.tsum_le_tsum ?_ (hA.expected_defect_summable z).norm (hA.defect_absolute_summable z)).trans ?_
  · intro i
    simpa [expect,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ:=killedStep μ i z) (defect μ H)
  · exact (hA.defect_absolute_summable z).tsum_le_of_sum_range_le hN

theorem rootRadius_integrable_one_step (z : State) : Integrable rootRadius (killed μ z) := by
  have hAbs : Integrable (fun x : ℝ=>|x|) μ := by
    refine ((integrable_const (1:ℝ)).add hA.finiteVariance).mono' ((show Measurable fun x : ℝ => |x| by fun_prop).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_abs]
      change |x|≤1+x^2
      nlinarith [sq_nonneg (|x|-1/2),sq_abs x]
  have hComp : Integrable (rootRadius∘flight z) μ := by
    refine ((integrable_const (1+|z.1|+2*|z.2|)).add (hAbs.const_mul 2)).mono'
      (root_radius_measurable.comp (measurable_flight_at z)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x=>by
      have h1 := root_radius_ge_one (flight z x)
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (show 0≤rootRadius (flight z x) by linarith)] using root_flight_le z x
  have hMap := (integrable_map_measure root_radius_measurable.aestronglyMeasurable
     (measurable_flight_at z).aemeasurable).2 hComp
  classical
  unfold killed
  rw [Kernel.piecewise_apply]
  split_ifs
  · rw [Kernel.restrict_apply]
    exact hMap.mono_measure Measure.restrict_le_self
  · simp

theorem global_profile_domination :
    ∃ C≥0,∀ z n,‖expect μ H n z‖≤C*(1+rootRadius z) := by
  obtain ⟨A,B,hA0,hB,hBnd⟩ := hA.finite_absolute_defect 0
  obtain ⟨K,hK,hProf⟩ := hA.growthH
  let C := K+A+B*tailWeight d 0
  have hT : 0≤tailWeight d 0 := tsum_nonneg fun i=> by
    unfold bandWeight
    exact mul_nonneg (hA.dNonnegative _) (Real.rpow_nonneg (by unfold bandR; positivity) _)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro z n
  have hR := root_radius_ge_one z
  have hN (j : ℕ) : expect μ H j z ≤ H z+∑ u∈Finset.range j,∫ v,|defect μ H v| ∂killedStep μ u z := by
    induction j with
    | zero => simp [expect_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hd := expect_defect μ H j z (hA.profile_integrable z)
      have hm := integral_mono (hA.defect_integrable z j) (hA.defect_integrable z j).abs
        (fun v=>le_abs_self (defect μ H v))
      unfold expect at hd ih ⊢
      linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤expect μ H n z from integral_nonneg hA.nonnegH)]
  have H₁ := hN n
  have H₂ := hBnd z n
  dsimp [C]
  nlinarith [hProf z,mul_nonneg hA0 (show 0≤rootRadius z by linarith)]

theorem V_killed_integrable (z : State) : Integrable (V μ H) (killed μ z) := by
  obtain ⟨C,hC,hB⟩ := hA.global_profile_domination
  have hg := ((integrable_const (1:ℝ)).add (hA.rootRadius_integrable_one_step z)).const_mul C
  exact hg.mono' hA.V_is_measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun v=>
    le_of_tendsto_of_tendsto' (hA.expected_profile_limit v).norm tendsto_const_nhds (hB v))

theorem actual_V_harmonic (z : State) :
    (∫ v,V μ H v ∂killed μ z)=V μ H z := by
  obtain ⟨C,hC,hB⟩ := hA.global_profile_domination
  have hg := ((integrable_const (1:ℝ)).add (hA.rootRadius_integrable_one_step z)).const_mul C
  have hin := tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (μ:=killed μ z) (F:=fun (n : ℕ) v=>expect μ H n v) (f:=V μ H)
    (fun v=>C*(1+rootRadius v))
    (.of_forall fun n=>(expect_measurable μ hA.measH n).aestronglyMeasurable)
    (.of_forall fun n=>.of_forall fun v=>hB v n) hg (.of_forall hA.expected_profile_limit)
  have hout := (hA.expected_profile_limit z).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique
    (hin.congr (fun n=>(expect_first_step μ H n z (hA.profile_integrable z (n+1))).symm)) hout

theorem compact_box_mass_zero (z : State) (R : ℝ) (hR : 1≤R) :
    Tendsto (fun n=>(killedStep μ n z).real (ball R)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hF⟩ := hA.freeBox R hR
  have hh := tendsto_one_div_add_atTop_nhds_zero_nat.pow 2 |>.const_mul C
  have hh' : Tendsto (fun n : ℕ=>C/((n:ℝ)+1)^2) atTop (𝓝 0) := by
    simpa [div_pow,div_eq_mul_inv] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'
    (fun _=>measureReal_nonneg) (hF z)

theorem normalized_H_difference_zero (z : State) :
    Tendsto (fun n=>expect μ H n z-expect μ h n z) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,hT,hM⟩ := hA.rootRadiusMoment z
  let δ := ε/(4*(1+T))
  have hδ : 0<δ := by unfold δ; positivity
  have hHalf : δ*T < ε/2 := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨R,hR,hOut⟩ := hA.normDiff δ hδ
  obtain ⟨A,hAn,hH⟩ := hA.growthH
  obtain ⟨B,hBn,hh⟩ := hA.growthh
  let L := (A+B)*R^(1/2:ℝ)
  have hLn : 0≤L := by unfold L; positivity
  have hInside (v : State) (hv : v∈ball R) : |H v-h v|≤L := by
    have H₂ : |H v-h v|≤ |H v|+|h v| := abs_sub _ _
    have hr : rootRadius v≤R^(1/2:ℝ) :=
      Real.rpow_le_rpow (by linarith [radius_one v]) hv (by norm_num)
    rw [abs_of_nonneg (hA.nonnegH v)] at H₂
    exact ((H₂.trans (add_le_add (hH v) (hh v))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))
  have hSmall : ∀ᶠ n : ℕ in atTop, L*(killedStep μ n z).real (ball R)<ε/2 := by
    have ht : Tendsto (fun n : ℕ=> L*(killedStep μ n z).real (ball R)) atTop (𝓝 0) := by
      simpa using (hA.compact_box_mass_zero z R hR).const_mul L
    exact ht.eventually_lt_const (half_pos hε)
  filter_upwards [hSmall] with n hn
  have hI := hA.profile_integrable z n
  have hi := hA.comparison_integrable z n
  have hLI : Integrable ((ball R).indicator (fun _=>L)) (killedStep μ n z) :=
    (integrable_const _).indicator (ball_measurable _)
  have hDI := (hM n).1.const_mul δ
  have hdom : ∀ v, |H v-h v|≤(ball R).indicator (fun _=>L) v+δ*rootRadius v := by
    intro v
    by_cases hv : v∈ball R
    · rw [Set.indicator_of_mem hv]; exact (hInside v hv).trans (le_add_of_nonneg_right (by have := root_radius_ge_one v; positivity))
    · rw [Set.indicator_of_notMem hv,zero_add]; exact hOut v hv
  have H₃ := integral_mono (hI.sub hi).abs (hLI.add hDI) hdom
  simp only [Pi.add_apply,Pi.sub_apply] at H₃
  rw [integral_add hLI hDI,integral_indicator (ball_measurable _),setIntegral_const,
    smul_eq_mul,integral_const_mul] at H₃
  rw [dist_zero_right,Real.norm_eq_abs]
  have H₄ : |expect μ H n z-expect μ h n z|≤∫ v,|H v-h v| ∂killedStep μ n z := by
    unfold expect
    rw [←integral_sub hI hi]
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_integral_le_integral_norm (μ:=killedStep μ n z) (H-h)
  have H₅ := mul_le_mul_of_nonneg_left (hM n).2 hδ.le
  linarith

theorem actual_original_profile_limit (z : State) :
    Tendsto (fun n=>expect μ h n z) atTop (𝓝 (V μ H z)) := by
  have hh := (hA.expected_profile_limit z).sub (hA.normalized_H_difference_zero z)
  simpa only [sub_sub_cancel,sub_zero] using hh


end KilledEstimates
end IRWHarmonic
