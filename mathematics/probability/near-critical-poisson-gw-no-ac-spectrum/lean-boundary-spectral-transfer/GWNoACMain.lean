import GWNoACSmoothing
import GWNoACSpectral

open scoped ENNReal BigOperators
open Set MeasureTheory Function
noncomputable section
namespace GWNoAC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem marked_average_eq (E : ℝ) (D δ : Measure ℝ)
    [IsProbabilityMeasure D] [IsProbabilityMeasure δ] (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b≤1)
    (hD : D = ENNReal.ofReal a • Measure.dirac 0 +
      ENNReal.ofReal b • Measure.dirac (-1/E) + ENNReal.ofReal (1-a-b) • δ)
    (T : ℝ → F ≃ₗᵢ[ℝ] F) (hT : ∀ x, StronglyMeasurable (fun d => T d x))
    (U H : F ≃ₗᵢ[ℝ] F) (hU : T 0 = U) (hH : ∀ x, T (-1/E) x = U (H x))
    (x : F) :
    randomIsometryAverage D T hT x = singleStep a b U H (randomIsometryAverage δ T hT) x := by
  have hC : 0 ≤ 1-a-b := by linarith
  let f : ℝ → F := fun d => T d x
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound (hT x).aestronglyMeasurable ‖x‖
      (Filter.Eventually.of_forall (fun d => by simp [f]))
  have hint (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) : Integrable f (ENNReal.ofReal u • μ) :=
    (hi μ).smul_measure ENNReal.ofReal_ne_top
  change (∫ d, f d ∂D) = _
  rw [hD,integral_add_measure ((hint (Measure.dirac 0) a).add_measure
    (hint (Measure.dirac (-1/E)) b)) (hint δ (1-a-b)),
    integral_add_measure (hint (Measure.dirac 0) a) (hint (Measure.dirac (-1/E)) b)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal hC, integral_dirac, f, hU, hH]
  simp [singleStep,averageOperator,weight3,action3,Fin.sum_univ_succ,add_assoc,randomIsometryAverage]

theorem probability_cavity_real_near_critical
    (κ C q : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hq : 0 ≤ q) :
    ∃ ε > 0, ∀ c s E : ℝ, 1 < c → c < 1+ε → 0 < s → s ≤ 1 →
    s=1-Real.exp (-(c*s)) →
    ∀ (D δ : Measure ℝ) [IsProbabilityMeasure D] [IsProbabilityMeasure δ]
      (ν : Measure ℂ) [IsProbabilityMeasure ν],
    (∀ᵐ z ∂ν,0≤z.im) → ν=cavityMixture (c*s) E D ν →
    (D = ENNReal.ofReal (zeroFinite (c*(1-s))) • Measure.dirac 0 +
      ENNReal.ofReal (singletonFinite (c*(1-s))) • Measure.dirac (-1/E) +
      ENNReal.ofReal (1-zeroFinite (c*(1-s))-singletonFinite (c*(1-s))) • δ) →
    ∀ (K : ℂ → F) (_ : StronglyMeasurable K) (M : ℝ), (∀ z, ‖K z‖≤M) →
      ((∀ᵐ z ∂ν,0<z.im) → smooth K ν ≠ 0) →
      (∀ j≥2, ‖smooth K (jSumLaw ν j)‖≤C*(j:ℝ)^q*‖smooth K ν‖) →
    ∀ (T : ℝ → F ≃ₗᵢ[ℝ] F) (_ : ∀ x,StronglyMeasurable (fun d => T d x))
      (U H : F ≃ₗᵢ[ℝ] F),
      (∀ d z, K (mobius (E+d) z) = T d (K z)) → T 0=U →
      (∀ x, T (-1/E) x=U (H x)) →
      ∀ n : ℕ, (n=1∨n=3) →
      (∀ v, κ*‖v‖^2≤‖v-H v‖^2+‖U^[n] v-H (U^[n] v)‖^2) →
      ∀ᵐ z ∂ν,z.im=0 := by
  let r := Real.sqrt (1-uniformLabelWeight^8*κ/2)
  let B := C*poissonGrowthConstant q
  have hx : 0 < uniformLabelWeight^8*κ/2 := div_pos (mul_pos (pow_pos uniform_label_positivity 8) hκ) (by norm_num)
  have hB : 0 ≤ B := by dsimp [B,poissonGrowthConstant]; positivity
  have hy : uniformLabelWeight^8 ≤ 1 := by
    simpa using pow_le_pow_left₀ uniform_label_positivity.le uniform_label_at_most_one 8
  have hlim : 0 ≤ 1-uniformLabelWeight^8*κ/2 := by
    nlinarith [mul_le_mul hy hκ1 hκ.le (show (0:ℝ)≤1 by norm_num)]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r^2=1-uniformLabelWeight^8*κ/2 := Real.sq_sqrt hlim
  have hr1 : r < 1 := by nlinarith
  let ε := min (1/32:ℝ) ((1-r)/(64*(B+1)))
  refine ⟨ε,lt_min (by norm_num) (div_pos (sub_pos.mpr hr1) (by positivity)),?_⟩
  intro c s E hc hcε hs hs1 fixed D δ instD instδ ν instν hn hLaw hD K hK M hM hPos hConv T hT U H hCov hU hH n hN hGap
  have hc32 : c≤1+1/32 := by dsimp [ε] at hcε; linarith [min_le_left (1/32:ℝ) ((1-r)/(64*(B+1)))]
  let x := c*s
  have hx0 : 0<x := by dsimp [x]; positivity
  have hxB : x≤16*(c-1) := near_critical_poisson_parameter c s hc (by linarith) hs hs1 fixed
  have hx1 : x≤1 := by linarith
  obtain hReal | hUpper := cavity_real_or_upper x E hx0 D ν hn hLaw
  · exact hReal
  exfalso
  let a := zeroFinite (c*(1-s))
  let b := singletonFinite (c*(1-s))
  let R := randomIsometryAverage δ T hT
  let f := smooth K ν
  let S := fun j => smooth K (randomMobius E D (jSumLaw ν j))
  let w := (conditionedWeight x 1).toReal
  let P : F →ₗ[ℝ] F := ∑ i, weight3 a b i • action3 U H R i
  let A : F →ₗ[ℝ] F := w • P
  have hP (v : F) : P v=singleStep a b U H R v := by
    simp [P,singleStep,averageOperator]
  obtain ⟨ha,hb,hab⟩ := label_uniform_near_critical c s hc hc32 hs hs1 fixed
  have hPC (v : F) : ‖P v‖≤‖v‖ := by
    rw [hP]
    exact singleStep_contract _ _ (uniform_label_positivity.le.trans ha)
      (uniform_label_positivity.le.trans hb) hab U H R (average_norm δ T hT) v
  have hPR (v : F) : ‖P^[4] v‖≤r*‖v‖ := by
    have h := uniform_single_step_quadratic c s κ hc hc32 hs hs1 fixed hκ U H R
      (average_norm δ T hT) n hN hGap v
    have hEq : (P : F→F)=singleStep a b U H R := funext hP
    rw [←hEq] at h
    have h2 : ‖P^[4] v‖^2 ≤ (r*‖v‖)^2 := by rw [mul_pow,hrsq]; exact h
    nlinarith [norm_nonneg (P^[4] v),mul_nonneg hr0 (norm_nonneg v)]
  have hw0 : 0≤w := ENNReal.toReal_nonneg
  have hw1 : w≤1 := by
    have he : conditionedWeight x 1 ≤ 1 := (ENNReal.le_tsum 1).trans_eq (conditioned_poisson_sum_one x hx0)
    exact_mod_cast ENNReal.toReal_mono ENNReal.one_ne_top he
  have hAC (v : F) : ‖A v‖≤‖v‖ := by
    change ‖w • P v‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_left (hPC v) hw0).trans (mul_le_of_le_one_left (norm_nonneg v) hw1)
  have hAR (v : F) : ‖A^[4] v‖≤r*‖v‖ := by
    rw [show A=w • P from rfl,scaled_iterate,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hw0 4)]
    exact (mul_le_mul_of_nonneg_left (hPR v) (pow_nonneg hw0 4)).trans
      (mul_le_of_le_one_left (mul_nonneg hr0 (norm_nonneg v)) (by simpa using pow_le_pow_left₀ hw0 hw1 4))
  have hj (j : ℕ) (hj : 2≤j) : ‖S j‖≤C*(j:ℝ)^q*‖f‖ := by
    letI : IsProbabilityMeasure (jSumLaw ν j) :=
      Measure.isProbabilityMeasure_map (show Measurable (fun z : Fin j→ℂ =>∑ i,z i) by fun_prop).aemeasurable
    exact (congrArg norm (smooth_mobius_average E D (jSumLaw ν j) K hK M hM T hT hCov)).le.trans
      ((average_norm D T hT _).trans (hConv j hj))
  obtain ⟨_, hTail⟩ := actual_smoothed_multichild_norm x hx0 hx1 C q hC hq f S hj
  have hFix := smooth_cavity_split x E D ν K hK M hM hLaw
  rw [smooth_mobius_average E D ν K hK M hM T hT hCov,
    marked_average_eq E D δ a b (uniform_label_positivity.le.trans ha) (uniform_label_positivity.le.trans hb)
      hab hD T hT U H hU hH, ← hP] at hFix
  change f = A f+∑' k : ℕ,(conditionedWeight x (k+2)).toReal • S (k+2) at hFix
  have hsmall : r+4*(B*x)<1 := by
    have hc' : c-1<(1-r)/(64*(B+1)) := by
      dsimp [ε] at hcε
      linarith [min_le_right (1/32:ℝ) ((1-r)/(64*(B+1)))]
    have hcmp := (lt_div_iff₀ (show 0<64*(B+1) by positivity)).mp hc'
    nlinarith [mul_le_mul_of_nonneg_left hxB hB]
  have hf0 := fixed_point_contradiction A hAC r (B*x) hAR hsmall _ _ hFix hTail
  exact hPos hUpper hf0

#print axioms probability_cavity_real_near_critical
end GWNoAC
