import FBMFastLikelihood

/-!
Uniform convergence of the exact infinite fast-factor moment products.
The logarithms are O(r_n²), where r_n=exp(-λ_n s) for the actual fast
OU endpoints, and the true squared fast diagonal is summable.
-/

noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PositiveHurstFBM

def fastFactorMoment (H : PositiveHurst) (s p : ℝ) (n : ℕ) : ℝ :=
  ∫ z : ℝ × ℝ, (fastEndpointDiagonalLikelihood H s n z)^p ∂
    ((gaussianReal 0 1).prod (gaussianReal 0 1))

private theorem logPrecisionFactor {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (p : ℝ) :
    Real.log ((Real.sqrt (a⁻¹))^p / Real.sqrt d) =
      -(p/2)*Real.log a - (1/2)*Real.log d := by
  have hi := inv_pos.mpr ha
  rw [Real.log_div (Real.rpow_pos_of_pos (Real.sqrt_pos.2 hi) _).ne' (Real.sqrt_pos.2 hd).ne',
    Real.log_rpow (Real.sqrt_pos.2 hi), Real.log_sqrt hi.le, Real.log_inv, Real.log_sqrt hd.le]
  ring

private theorem abs_log_one_sub_small {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1/2) :
    |Real.log (1-x)| ≤ 2*x := by
  have h1 : 0 < 1-x := by linarith
  rw [abs_of_nonpos (Real.log_nonpos h1.le (by linarith))]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  refine h.trans ?_
  have he : (1-x)⁻¹-1 = x/(1-x) := by field_simp [h1.ne'] <;> ring
  rw [he]
  exact (div_le_iff₀ h1).2 (by nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)])

theorem log_fastFactorMoment (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (n : ℕ) {p : ℝ} (hk : |(p-1)*fastEndpointR H s n| < 1) :
    0 < fastFactorMoment H s p n ∧
      Real.log (fastFactorMoment H s p n) =
        (1-p)/2 * Real.log (1-(fastEndpointR H s n)^2) -
          (1/2)*Real.log (1-((p-1)*fastEndpointR H s n)^2) := by
  let r := fastEndpointR H s n
  have hr := fastEndpointR_pos H s n
  have hr' := fastEndpointR_lt_one H hs n
  change 0 < r at hr
  change r < 1 at hr'
  change |(p-1)*r| < 1 at hk
  have hA : 0 < 1+r := by linarith
  have hB : 0 < 1-r := by linarith
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hk
  have hC : 0 < 1-(p-1)*r := by linarith
  have hD : 0 < 1+(p-1)*r := by linarith
  have heA : momentPrecision (1+r)⁻¹ p = (1-(p-1)*r)/(1+r) := by
    unfold momentPrecision
    field_simp [hA.ne'] <;> ring
  have heB : momentPrecision (1-r)⁻¹ p = (1+(p-1)*r)/(1-r) := by
    unfold momentPrecision
    field_simp [hB.ne'] <;> ring
  have hAp : 0 < momentPrecision (1+r)⁻¹ p := heA.symm ▸ div_pos hC hA
  have hBp : 0 < momentPrecision (1-r)⁻¹ p := heB.symm ▸ div_pos hD hB
  have hP : 0 < (Real.sqrt ((1+r)⁻¹))^p / Real.sqrt (momentPrecision (1+r)⁻¹ p) :=
    div_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (inv_pos.mpr hA)) _) (Real.sqrt_pos.2 hAp)
  have hM : 0 < (Real.sqrt ((1-r)⁻¹))^p / Real.sqrt (momentPrecision (1-r)⁻¹ p) :=
    div_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (inv_pos.mpr hB)) _) (Real.sqrt_pos.2 hBp)
  have hm : fastFactorMoment H s p n =
      ((Real.sqrt ((1+r)⁻¹))^p / Real.sqrt (momentPrecision (1+r)⁻¹ p)) *
      ((Real.sqrt ((1-r)⁻¹))^p / Real.sqrt (momentPrecision (1-r)⁻¹ p)) :=
    integral_fastEndpointDiagonalLikelihood_rpow H hs n hk
  refine ⟨?_,?_⟩
  · rw [hm]
    exact mul_pos hP hM
  · change Real.log (fastFactorMoment H s p n) =
      (1-p)/2 * Real.log (1-r^2) - (1/2)*Real.log (1-((p-1)*r)^2)
    rw [hm,Real.log_mul hP.ne' hM.ne',logPrecisionFactor hA hAp,logPrecisionFactor hB hBp,heA,heB,
      Real.log_div hC.ne' hA.ne',Real.log_div hD.ne' hB.ne']
    have hAB : Real.log (1+r) + Real.log (1-r) = Real.log (1-r^2) := by
      rw [← Real.log_mul hA.ne' hB.ne']
      congr 1
      ring
    have hCD : Real.log (1-(p-1)*r) + Real.log (1+(p-1)*r) =
        Real.log (1-((p-1)*r)^2) := by
      rw [← Real.log_mul hC.ne' hD.ne']
      congr 1
      ring
    linear_combination ((1-p)/2)*hAB - (1/2)*hCD

theorem abs_log_fastFactorMoment_bound (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (n : ℕ) {p : ℝ} (hr : fastEndpointR H s n ≤ 1/2)
    (hpr : |(p-1)*fastEndpointR H s n| ≤ 1/2) :
    |Real.log (fastFactorMoment H s p n)| ≤
      (|1-p| + (p-1)^2)*(fastEndpointR H s n)^2 := by
  let r := fastEndpointR H s n
  have hr₀ : 0 ≤ r := (fastEndpointR_pos H s n).le
  have h₁ : r^2 ≤ 1/2 := by
    have hle := (sq_le_sq₀ hr₀ (show 0 ≤ (1:ℝ)/2 by norm_num)).2 hr
    norm_num at hle ⊢
    linarith
  have h₂ : ((p-1)*r)^2 ≤ 1/2 := by
    have hle := (sq_le_sq₀ (abs_nonneg ((p-1)*r)) (show 0 ≤ (1:ℝ)/2 by norm_num)).2 hpr
    rw [sq_abs] at hle
    norm_num at hle ⊢
    linarith
  have hh := (log_fastFactorMoment H hs n (hpr.trans_lt (by norm_num))).2
  change Real.log (fastFactorMoment H s p n) =
    (1-p)/2 * Real.log (1-r^2) - (1/2)*Real.log (1-((p-1)*r)^2) at hh
  rw [hh]
  calc
    _ ≤ |(1-p)/2 * Real.log (1-r^2)| + |(1/2)*Real.log (1-((p-1)*r)^2)| := abs_sub _ _
    _ ≤ (|1-p|/2)*(2*r^2) + (1/2)*(2*((p-1)*r)^2) := by
      rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num),
        abs_of_nonneg (show 0 ≤ (1:ℝ)/2 by norm_num)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (abs_log_one_sub_small (sq_nonneg _) h₁) (div_nonneg (abs_nonneg _) (by positivity)))
        (mul_le_mul_of_nonneg_left (abs_log_one_sub_small (sq_nonneg _) h₂) (by positivity))
    _ = _ := by change _ = (|1-p| + (p-1)^2)*r^2; ring

theorem fastMoment_summable_log (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (p : ℝ)
    (hsmall : ∀ n, fastEndpointR H s n ≤ 1/2 ∧ |(p-1)*fastEndpointR H s n| ≤ 1/2) :
    Summable (fun n ↦ Real.log (fastFactorMoment H s p n)) := by
  have hSq : Summable (fun n ↦ (fastEndpointR H s n)^2) :=
    summable_fast_diagonal_sq H hs
  exact (hSq.mul_left (|1-p| + (p-1)^2)).of_norm_bounded fun n ↦ by
    simpa only [Real.norm_eq_abs] using
      abs_log_fastFactorMoment_bound H hs n (hsmall n).1 (hsmall n).2

theorem fastMoment_hasProd_positive (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (p : ℝ)
    (hsmall : ∀ n, fastEndpointR H s n ≤ 1/2 ∧ |(p-1)*fastEndpointR H s n| ≤ 1/2) :
    ∃ c : ℝ, 0 < c ∧ HasProd (fastFactorMoment H s p) c := by
  let c := ∑' n, Real.log (fastFactorMoment H s p n)
  have hc : Tendsto (fun F : Finset ℕ ↦ ∑ n ∈ F, Real.log (fastFactorMoment H s p n)) atTop (𝓝 c) :=
    (fastMoment_summable_log H hs p hsmall).hasSum
  have hp (n : ℕ) : 0 < fastFactorMoment H s p n :=
    (log_fastFactorMoment H hs n ((hsmall n).2.trans_lt (by norm_num))).1
  refine ⟨Real.exp c,Real.exp_pos c,?_⟩
  change Tendsto (fun F : Finset ℕ ↦ ∏ n ∈ F, fastFactorMoment H s p n) atTop (𝓝 (Real.exp c))
  convert Real.continuous_exp.continuousAt.tendsto.comp hc using 1
  funext F
  have he (n : ℕ) : Real.exp (Real.log (fastFactorMoment H s p n)) = fastFactorMoment H s p n :=
    Real.exp_log (hp n)
  simp only [Function.comp_apply,Real.exp_sum,he]

theorem fastEndpointR_le_crossNorm (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    fastEndpointR H s n ≤ ‖endpointCross H s‖ := by
  let i : LatentCoordinate := .inr (true,n)
  let x : LatentCoeff := lp.single 2 i (1 : ℝ)
  have hx : ‖x‖ = 1 := by
    rw [show x = lp.single 2 i (1 : ℝ) from rfl,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have he : ⟪x,endpointCross H s x⟫_ℝ = fastEndpointR H s n :=
    (endpointCross_matrix H s i i).trans (fastEndpoints_actualPairCov H hs true n)
  calc
    _ = |⟪x,endpointCross H s x⟫_ℝ| := by rw [he,abs_of_pos (fastEndpointR_pos H s n)]
    _ ≤ ‖x‖ * ‖endpointCross H s x‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by simpa only [hx,one_mul,mul_one] using (endpointCross H s).le_opNorm x

/-- One true lag works for every inverse through fourth moment
required by the fast likelihood and slow-regression density proof. -/
theorem fastMoment_large_lag_products (H : PositiveHurst) :
    ∃ s : ℝ, 0 < s ∧ ‖endpointCross H s‖ < 1/8 ∧
      ∀ p : ℝ, -1 ≤ p → p ≤ 4 → ∃ c : ℝ, 0 < c ∧ HasProd (fastFactorMoment H s p) c := by
  have he : ∀ᶠ s : ℝ in atTop, ‖endpointCross H s‖ < 1/8 :=
    (endpointCross_tendsto_zero H).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨s,hs,hN⟩ := ((eventually_gt_atTop (0 : ℝ)).and he).exists
  refine ⟨s,hs,hN,fun p hLo hHi ↦ fastMoment_hasProd_positive H hs p fun n ↦ ?_⟩
  have rlt : fastEndpointR H s n < 1/8 := (fastEndpointR_le_crossNorm H hs.le n).trans_lt hN
  have hr := fastEndpointR_pos H s n
  have hp : |p-1| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨by linarith,?_⟩
  rw [abs_mul,abs_of_pos hr]
  have hprod := mul_le_mul_of_nonneg_right hp hr.le
  linarith

#print axioms log_fastFactorMoment
#print axioms fastMoment_hasProd_positive
#print axioms fastMoment_large_lag_products

end PositiveHurstFBM
