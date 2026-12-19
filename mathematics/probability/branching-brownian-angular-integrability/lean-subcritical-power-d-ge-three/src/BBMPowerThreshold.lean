import BBMConvergentTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent

noncomputable def powerWitness (x : ℝ) := (max 1 x)^4

theorem powerWitness_cont : Continuous powerWitness := (continuous_const.max continuous_id).pow 4

theorem powerWitness_pos (x : ℝ) : 0<powerWitness x :=
  pow_pos (zero_lt_one.trans_le (le_max_left _ _)) 4

theorem powerWitness_mono : Monotone powerWitness := by
  intro x y h
  exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl h) 4

theorem powerWitness_potter : PotterControl powerWitness 1 4 1 := by
  refine ⟨zero_lt_one, by norm_num,le_rfl,powerWitness_cont.measurable,
    fun x _ => powerWitness_pos x, ?_⟩
  intro x hx y hy
  have hxy : 0 < x/y := div_pos (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)
  unfold powerWitness
  rw [max_eq_right hx,max_eq_right hy,← div_pow,one_mul]
  by_cases h : 1≤x/y
  · apply le_max_of_le_right
    convert Real.rpow_le_rpow_of_exponent_le h (show (4:ℝ)≤3*4/2 by norm_num) using 1
    norm_num
  · apply le_max_of_le_left
    convert Real.rpow_le_rpow_of_exponent_ge hxy (le_of_not_ge h)
      (show (4:ℝ)/2≤4 by norm_num) using 1
    norm_num

theorem powerWitness_criterion {p : ℝ} (hp : 0<p) (hp2 : p≤2) :
    (∫⁻ y in Ioi (1:ℝ),logCriterion powerWitness p y)≠⊤ := by
  have hq : 4*(-1/p) < -1 := by
    have h : (1:ℝ) < 4/p := (lt_div_iff₀ hp).2 (by linarith)
    linarith [show 4*(-1/p) = -(4/p) by ring]
  have hInt := integrableOn_Ioi_rpow_of_lt hq (show (0:ℝ)<1 by norm_num)
  have hnon : ∀ᵐ y ∂(volume.restrict (Ioi (1:ℝ))), 0≤y^(4*(-1/p)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with y hy
    exact Real.rpow_nonneg (zero_le_one.trans hy.le) _
  have hEq : (∫⁻ y in Ioi (1:ℝ),logCriterion powerWitness p y) =
      ∫⁻ y in Ioi (1:ℝ),ENNReal.ofReal (y^(4*(-1/p))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with y hy
    unfold logCriterion powerWitness
    rw [max_eq_right hy.le, ← Real.rpow_natCast y 4,← Real.rpow_mul (zero_le_one.trans hy.le)]
    norm_num
  rw [hEq,← ofReal_integral_eq_lintegral_ofReal hInt hnon]
  exact ENNReal.ofReal_ne_top


theorem below_critical_growth {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∃ C > (0:ℝ), ∀ x ≥ 0,
      ENNReal.ofReal (x^p) ≤ 1 + ENNReal.ofReal C * criticalCost powerWitness q x := by
  let ε := (q-p)/4
  let A := Real.log (Real.exp 1+1) + ε⁻¹
  have hε : 0<ε := by dsimp [ε]; linarith
  have hlog : 0 ≤ Real.log (Real.exp 1+1) :=
    Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)])
  have hA : 0<A := add_pos_of_nonneg_of_pos hlog (inv_pos.mpr hε)
  refine ⟨A^4,pow_pos hA _,fun x hx => ?_⟩
  by_cases h : x≤1
  · exact (show ENNReal.ofReal (x^p) ≤ 1 by
      simpa using ENNReal.ofReal_le_ofReal (Real.rpow_le_one hx h hp.le)).trans le_self_add
  · have hx1 : 1≤x := le_of_not_ge h
    have hxp : 0<x := zero_lt_one.trans_le hx1
    have hlogx : Real.log x ≤ ε⁻¹*x^ε := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp ε)
      rw [Real.log_rpow hxp] at hlog
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hε).2
      linarith
    have he : (Real.exp 1+x) ≤ (Real.exp 1+1)*x := by
      nlinarith [mul_nonneg (Real.exp_nonneg 1) (sub_nonneg.mpr hx1)]
    have hlogplus := Real.log_le_log (by positivity : 0 < Real.exp 1+x) he
    rw [Real.log_mul (by positivity) hxp.ne'] at hlogplus
    have hxe : 1≤x^ε := Real.one_le_rpow hx1 hε.le
    have hvirt : Real.log (Real.exp 1+x) ≤ A*x^ε := by
      dsimp [A]
      nlinarith only [hlogplus, hlogx, mul_nonneg hlog (sub_nonneg.mpr hxe)]
    have hlogone : 1≤Real.log (Real.exp 1+x) := by
      calc
        _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
    have hcrit : (max 1 (Real.log (Real.exp 1+x)))^4 ≤ A^4*x^(q-p) := by
      rw [max_eq_right hlogone]
      have heq : (x^ε)^4 = x^(q-p) := by
        rw [← Real.rpow_natCast (x^ε) 4, ← Real.rpow_mul hx]
        congr 1; dsimp [ε]; norm_num
      rw [← heq, ← mul_pow]
      exact pow_le_pow_left₀ (zero_le_one.trans hlogone) hvirt _
    have hprod : x^p * powerWitness (Real.log (Real.exp 1+x)) ≤ A^4*x^q := by
      have hil := mul_le_mul_of_nonneg_left hcrit (Real.rpow_nonneg hx p)
      unfold powerWitness
      refine hil.trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hxp]
      congr 2; ring
    have hs : x^p ≤ A^4*(x^q/powerWitness (Real.log (Real.exp 1+x))) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (powerWitness_pos _)).2 hprod
    refine (ENNReal.ofReal_le_ofReal hs).trans ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hA.le _)]
    exact le_add_self


theorem actual_bbm_subcritical_power_dimensions_ge_three
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (σ : Measure Θ) [IsFiniteMeasure σ]
    {D : ℕ} {Zlim : Ω × Θ → ℝ}
    (hD : 3 ≤ D) (B : ActualProjectedBBM μ powerWitness D Zlim)
    (hZ : ∀ᵐ ω ∂μ, ∀ᵐ θ ∂σ, 0 ≤ Zlim (ω,θ)) :
    ∀ᵐ ω ∂μ, ∀ p : ℝ, 1 ≤ p → p < criticalP D →
      MemLp (fun θ => Zlim (ω,θ)) (ENNReal.ofReal p) σ := by
  have hD' : (3:ℝ) ≤ D := by exact_mod_cast hD
  have hrad : (1/2:ℝ) ≤ radialA D := by unfold radialA; linarith
  have hp : 0 < criticalP D := by unfold criticalP; positivity
  have hp₂ : criticalP D ≤ 2 := by
    unfold criticalP
    have h : (1:ℝ)/(2*radialA D) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  filter_upwards [hZ, actual_bbm_critical_convergent μ σ hD B powerWitness_potter
      powerWitness_cont powerWitness_pos (fun u _ v huv => powerWitness_mono huv)
      (powerWitness_criterion hp hp₂)] with ω hpos hcrit
  intro p hp1 hpq
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨C, hC, hCbound⟩ := below_critical_growth hp0 hpq
  have hS : Measurable (fun θ => Zlim (ω,θ)) := B.ZlimMeas.comp
    (measurable_const.prodMk measurable_id)
  refine ⟨hS.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have hpt : (∫⁻ θ, ‖Zlim (ω,θ)‖ₑ ^ p ∂σ) ≤
      ∫⁻ θ, 1 + ENNReal.ofReal C * criticalCost powerWitness (criticalP D) (Zlim (ω,θ)) ∂σ := by
    apply lintegral_mono_ae
    filter_upwards [hpos] with θ hθ
    rw [Real.enorm_eq_ofReal hθ,ENNReal.ofReal_rpow_of_nonneg hθ hp0.le]
    exact hCbound _ hθ
  apply ne_of_lt
  apply lt_of_le_of_lt hpt
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hcrit)⟩

#print axioms actual_bbm_subcritical_power_dimensions_ge_three
end BBMConvergent
