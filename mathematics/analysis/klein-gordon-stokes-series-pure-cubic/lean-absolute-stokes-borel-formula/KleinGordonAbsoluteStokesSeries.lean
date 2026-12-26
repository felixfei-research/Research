import KleinGordonActualHardyCoefficients

open scoped ENNReal NNReal
open Set Filter Finset
namespace KGActual
set_option maxHeartbeats 1600000

theorem inverse_succ_sq_summable : Summable (fun m : ℕ=> (((m+1:ℕ):ℝ)⁻¹)^2) := by
  have ht (N : ℕ) : (∑ m ∈ range N,(((m+1:ℕ):ℝ)⁻¹-((m+2:ℕ):ℝ)⁻¹)) = 1-((N+1:ℕ):ℝ)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  apply summable_of_sum_range_le (c:=2) (fun _=>sq_nonneg _)
  intro N
  calc
    _ ≤ ∑ m ∈ range N,2*(((m+1:ℕ):ℝ)⁻¹-((m+2:ℕ):ℝ)⁻¹) := by
      apply sum_le_sum
      intro m hm
      have h1 : 0<((m:ℝ)+1) := by positivity
      have h2 : 0<((m:ℝ)+2) := by positivity
      push_cast
      field_simp
      nlinarith
    _ ≤ 2 := by
      rw [←mul_sum,ht]
      have h : 0≤((N+1:ℕ):ℝ)⁻¹ := by positivity
      linarith

theorem actual_source_endpoint_norm_series (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (n : ℤ) :
    Summable (fun m=>‖borelSource c (constructedBorel c) m n‖*firstOddResonance^m) := by
  let μ := firstOddResonance
  let a := fun m=>borelSource c (constructedBorel c) m n
  let d := derivativeTaylorCoefficient c n
  obtain ⟨B,hB,hbound⟩ := actual_derivative_hardy_bound c C q hc3 hC hq hc n
  have hWeighted : Summable (fun m=> (‖d m‖*μ^m)^2) := by
    apply summable_of_sum_range_le (c:=B) (fun _=>sq_nonneg _)
    intro N
    let S := fun r : ℝ=>∑ m ∈ range N,‖d m‖^2*r^(2*m)
    have hS : Continuous S := continuous_finset_sum _ (fun _ _=>continuous_const.mul (continuous_id.pow _))
    have he : ∀ᶠ r : ℝ in nhdsWithin μ (Iio μ),S r≤B := by
      have h1 : ∀ᶠ r : ℝ in nhdsWithin μ (Iio μ),1≤r := by
        have h1' : ∀ᶠ r : ℝ in nhds μ, 1<r := isOpen_Ioi.mem_nhds (show μ∈Set.Ioi (1:ℝ) by change 1<firstOddResonance;linarith [firstOddResonance_range.1])
        exact (h1'.filter_mono nhdsWithin_le_nhds).mono fun r hr=>hr.le
      filter_upwards [h1,self_mem_nhdsWithin] with r hr hrμ
      exact hbound r hr hrμ N
    have h : S μ≤B := le_of_tendsto (hS.continuousAt.continuousWithinAt.tendsto) he
    convert h using 1
    apply sum_congr rfl
    intro m hm
    rw [mul_pow,←pow_mul,mul_comm m 2]
  have hμ : 0≤μ := by linarith [firstOddResonance_range.1]
  have hMajor : Summable (fun m=>μ/2*((‖d m‖*μ^m)^2+(((m+1:ℕ):ℝ)⁻¹)^2)) :=
    (hWeighted.add inverse_succ_sq_summable).mul_left _
  apply (summable_nat_add_iff 1).1
  apply hMajor.of_nonneg_of_le
  · intro m;positivity
  · intro m
    change ‖a (m+1)‖*μ^(m+1)≤μ/2*((‖d m‖*μ^m)^2+(((m+1:ℕ):ℝ)⁻¹)^2)
    have h1 : (0:ℝ)<((m+1:ℕ):ℝ) := by positivity
    have hd : ‖d m‖=((m+1:ℕ):ℝ)*‖a (m+1)‖ := by
      unfold d derivativeTaylorCoefficient a
      rw [norm_mul,Complex.norm_natCast]
    let X := ‖d m‖*μ^m
    let Y := ((m+1:ℕ):ℝ)⁻¹
    have hXY : ‖a (m+1)‖*μ^(m+1)=μ*X*Y := by
      unfold X Y
      rw [hd,pow_succ]
      field_simp
    rw [hXY]
    have hsq : 2*X*Y≤X^2+Y^2 := by nlinarith [sq_nonneg (X-Y)]
    have hh := mul_le_mul_of_nonneg_left hsq (show 0≤μ/2 by positivity)
    linarith

/-- Absolute convergence at μ of the original exact coefficient series of
the actual full nonlinear source. Its sum is the previously constructed
common interior/exterior source endpoint, rather than a merely formal or
Abel value. -/
theorem actual_source_endpoint_absolute_series (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (n : ℤ)
    (Gμ : Wiener) (hG : Tendsto (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc))
      (nhdsWithin (firstOddResonance:ℂ) {p:ℂ | (firstOddResonance:ℂ)-p∈Complex.slitPlane}) (nhds Gμ)) :
    Summable (fun m=>‖((firstOddResonance:ℂ)^m)*borelSource c (constructedBorel c) m n‖) ∧
    HasSum (fun m=>((firstOddResonance:ℂ)^m)*borelSource c (constructedBorel c) m n) (Gμ n) := by
  let μ : ℂ := (firstOddResonance:ℂ)
  let A := fun m=>μ^m*borelSource c (constructedBorel c) m n
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  have hμ : 0<firstOddResonance := by linarith [firstOddResonance_range.1]
  have hnorm : Summable (fun m=>‖A m‖) := by
    unfold A μ
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hμ,mul_comm]
    simpa only [mul_comm] using actual_source_endpoint_norm_series c C q hc3 hC hq hc n
  refine ⟨hnorm,?_⟩
  have hA := hnorm.of_norm.hasSum
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hA.tendsto_sum_nat
  have hp : Tendsto (fun t : ℝ=>μ*(t:ℂ)) (nhdsWithin (1:ℝ) (Iio 1))
      (nhdsWithin μ {p:ℂ | μ-p∈Complex.slitPlane}) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have h : Tendsto (fun t:ℝ=>μ*(t:ℂ)) (nhds (1:ℝ)) (nhds μ) := by
        simpa using ((continuous_const.mul Complex.continuous_ofReal).continuousAt (x:=(1:ℝ))).tendsto
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [show μ-μ*(t:ℂ)=((firstOddResonance*(1-t):ℝ):ℂ) by unfold μ;push_cast;ring]
      exact Complex.ofReal_mem_slitPlane.mpr (mul_pos hμ (sub_pos.mpr ht))
  have hGL : Tendsto (fun t:ℝ=>G (μ*(t:ℂ)) n) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (Gμ n)) :=
    (wienerCoordinate n).continuous.continuousAt.tendsto.comp (hG.comp hp)
  have hoff : ∀ᶠ t : ℝ in nhdsWithin (1:ℝ) (Iio 1),0<t ∧ t<1 := by
    have h1 : ∀ᶠ t : ℝ in nhds 1,0<t := isOpen_Ioi.mem_nhds (by norm_num : (1:ℝ)∈Set.Ioi (0:ℝ))
    have h2 : ∀ᶠ t : ℝ in nhdsWithin (1:ℝ) (Iio 1),0<t := h1.filter_mono nhdsWithin_le_nhds
    exact h2.and self_mem_nhdsWithin
  have hEq : (fun t:ℝ=>∑' m,A m*(t:ℂ)^m) =ᶠ[nhdsWithin (1:ℝ) (Iio 1)] (fun t=>G (μ*(t:ℂ)) n) := by
    filter_upwards [hoff] with t ht
    have hw : ‖μ*(t:ℂ)‖<firstOddResonance := by
      unfold μ
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hμ,abs_of_pos ht.1]
      nlinarith [mul_pos hμ (sub_pos.mpr ht.2)]
    rw [←(actual_source_coefficients_inside_disk c C q hc3 hC hq hc _ hw n).tsum_eq]
    apply tsum_congr
    intro m
    rw [mul_pow]
    unfold A
    ring
  have hAbel' : Tendsto (fun t:ℝ=>∑' m,A m*(t:ℂ)^m) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (∑' m,A m)) :=
    hAbel
  have hE := tendsto_nhds_unique hAbel' (hGL.congr' hEq.symm)
  exact hE ▸ hA

end KGActual
#print axioms KGActual.actual_source_endpoint_norm_series
#print axioms KGActual.actual_source_endpoint_absolute_series
