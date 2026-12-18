import GinibreBulkCutoffDefinitions

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace GinibreWall

theorem bulkCutoff_strong_iterate (T : ℕ → BulkL2 →L[ℂ] BulkL2) (U : BulkL2 →L[ℂ] BulkL2)
    (hT : ∀ n x, ‖T n x‖ ≤ ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (U x))) (m : ℕ) (f : BulkL2) :
    Tendsto (fun n => (T n)^[m] f) atTop (𝓝 (U^[m] f)) := by
  induction m with
  | zero => simpa using tendsto_const_nhds (x := f)
  | succ m ih =>
    have he : Tendsto (fun n => T n ((T n)^[m] f) - T n (U^[m] f)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hh : Tendsto (fun n => ‖(T n)^[m] f - U^[m] f‖) atTop (𝓝 0) := by
        simpa using (ih.sub (tendsto_const_nhds (x := U^[m] f))).norm
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
      rw [← map_sub]
      exact hT _ _
    have hh := he.add (h (U^[m] f))
    simpa only [sub_add_cancel, zero_add, Function.iterate_succ_apply'] using hh

theorem bulkCutoff_hasIteratedCoeff
    (B : BulkL2 ≃ₗᵢ[ℂ] BulkSeqL2) (T : BulkL2 →L[ℂ] BulkL2) (a : ℕ → ℝ)
    (h : ∀ f j, B (T f) j = (a j : ℂ) * B f j) (m : ℕ) (f : BulkL2) (j : ℕ) :
    B (T^[m] f) j = (a j : ℂ)^m * B f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', h, ih, pow_succ']
    ring

theorem bulkCutoff_hasIteratedAE
    (T : BulkL2 →L[ℂ] BulkL2) (a : ℝ → ℝ)
    (h : ∀ f, bulkFourierL2Unitary (T f) =ᵐ[volume]
       fun p => (a p : ℂ)*bulkFourierL2Unitary f p) (m : ℕ) (f : BulkL2) :
    bulkFourierL2Unitary (T^[m] f) =ᵐ[volume]
       fun p => (a p : ℂ)^m * bulkFourierL2Unitary f p := by
  induction m with
  | zero => simp
  | succ m ih =>
    change bulkFourierL2Unitary ((T : BulkL2 → BulkL2)^[m+1] f) =ᵐ[volume] _
    rw [Function.iterate_succ_apply']
    filter_upwards [h ((T : BulkL2 → BulkL2)^[m] f), ih] with x hx hy
    rw [hx,hy,pow_succ']
    ring

theorem bulkCutoff_power_dominates
    (B : BulkL2 ≃ₗᵢ[ℂ] BulkSeqL2) (T S : BulkL2 →L[ℂ] BulkL2)
    (a : ℕ → ℝ) (sel : ℕ → Prop) [DecidablePred sel] (t : ℝ)
    (ha : ∀ j, sel j → 0 ≤ t ∧ t ≤ a j)
    (h : ∀ f j, B (T f) j = (a j : ℂ) * B f j)
    (hS : ∀ f j, B (S f) j = if sel j then B f j else 0)
    (ht : 0 ≤ t) (m : ℕ) (f : BulkL2) :
    t^m * ‖S f‖ ≤ ‖T^[m] f‖ := by
  have hnorm : ‖(t^m : ℝ) • S f‖ ≤ ‖T^[m] f‖ := by
    rw [← B.norm_map ((t^m:ℝ) • S f), ← B.norm_map (T^[m] f)]
    apply bulkCutoff_seq_norm_mono
    intro j
    have hs : (t^m : ℝ) • S f = (((t^m : ℝ) : ℂ)) • S f := by
      rw [← IsScalarTower.algebraMap_smul ℂ]
      rfl
    rw [hs,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hS,bulkCutoff_hasIteratedCoeff B T a h]
    by_cases hj : sel j
    · rw [if_pos hj, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg ht _), norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((ha j hj).1.trans (ha j hj).2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (ha j hj).2 _) (norm_nonneg _)
    · simp [hj]; positivity
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)] at hnorm

theorem bulkCutoff_power_supported_bound (T : BulkL2 →L[ℂ] BulkL2) (a : ℝ → ℝ)
    (h : ∀ f, bulkFourierL2Unitary (T f) =ᵐ[volume]
      fun p => (a p : ℂ) * bulkFourierL2Unitary f p) (m : ℕ) (f : BulkL2)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary f p ≠ 0 → |a p| ≤ C) :
    ‖T^[m] f‖ ≤ C^m * ‖f‖ := by
  suffices hh : ‖T^[m] f‖ ≤ ‖(((C^m : ℝ) : ℂ)) • f‖ by
    rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hC _)] at hh
  rw [← bulkFourierL2Unitary.norm_map (T^[m] f), ← bulkFourierL2Unitary.norm_map (_ • f),
    map_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [bulkCutoff_hasIteratedAE T a h m f, hf,
    Lp.coeFn_smul (((C^m : ℝ) : ℂ)) (bulkFourierL2Unitary f)] with p hp hfp hsp
  rw [hp,hsp,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hC _)]
  by_cases hpf : bulkFourierL2Unitary f p = 0
  · simp [hpf]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hfp hpf) _) (norm_nonneg _)

theorem bulkCutoff_strong_vanish_of_power
    (T : ℕ → BulkL2 →L[ℂ] BulkL2) (U : BulkL2 →L[ℂ] BulkL2)
    (S : ℕ → BulkL2 →L[ℂ] BulkL2) (f : BulkL2) (t C : ℝ)
    (ht : 0 < t) (hC : 0 ≤ C) (hc : C < t)
    (hT : ∀ n x, ‖T n x‖ ≤ ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (U x)))
    (hdom : ∀ n m, t^m * ‖S n f‖ ≤ ‖(T n)^[m] f‖)
    (hsup : ∀ m, ‖U^[m] f‖ ≤ C^m * ‖f‖) :
    Tendsto (fun n => S n f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hr : Tendsto (fun m : ℕ => (C/t)^m * ‖f‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hC ht.le)
      ((div_lt_one ht).2 hc)).mul (tendsto_const_nhds (x := ‖f‖))
  rw [Metric.tendsto_atTop] at hr
  obtain ⟨m, hm⟩ := hr (ε/2) (by positivity)
  have hbr : (C/t)^m * ‖f‖ < ε/2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq, abs_div] using hm m le_rfl)
  have hh := (bulkCutoff_strong_iterate T U hT h m f).norm
  rw [Metric.tendsto_atTop] at hh
  obtain ⟨M,hM⟩ := hh (ε*t^m/2) (by positivity)
  refine ⟨M,fun n hn => ?_⟩
  have hMt : ‖(T n)^[m] f‖ - ‖U^[m] f‖ < ε*t^m/2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hM n hn)
  have ht' : 0 < t^m := pow_pos ht _
  have hbr' : C^m * ‖f‖ < ε/2*(t^m) := by
    rw [← div_lt_iff₀ ht']
    simpa [div_pow, div_mul_eq_mul_div] using hbr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hnot
  have hh' := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) ht'.le
  nlinarith [hdom n m, hsup m]

#print axioms bulkCutoff_strong_vanish_of_power

end GinibreWall
