import GinibreFiniteGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped Topology BigOperators
namespace GinibreWall

noncomputable def diskWord (w : List Bool) (t θ : ℝ) : ℂ :=
  ((Real.sqrt (2*t) ^ w.length : ℝ) : ℂ) *
    Complex.exp ((displacement w : ℂ) * Complex.I * (θ:ℂ))

noncomputable def diskMean (F : ℝ → ℝ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, F t θ)

theorem angular_integer_integral (d : ℤ) :
    ((2*Real.pi:ℝ):ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..2*Real.pi, Complex.exp ((d:ℂ)*Complex.I*(θ:ℂ))) =
      if d = 0 then 1 else 0 := by
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  by_cases hz : d = 0
  · subst d
    simp
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · rw [if_neg hz, integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero)]
    have he : (d:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ) = (d:ℂ)*(2*Real.pi*Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- The finite word moments are exactly angular/radial averages of the disk
symbol, using integer cancellation rather than a limiting angular assertion. -/
theorem diskMean_word (w : List Bool) : diskMean (diskWord w) = moment w := by
  unfold diskMean diskWord moment
  have h (t : ℝ) : ((2*Real.pi:ℝ):ℂ)⁻¹ *
      (((Real.sqrt (2*t) ^ w.length : ℝ):ℂ) *
       (∫ θ in (0:ℝ)..2*Real.pi, Complex.exp ((displacement w:ℂ)*Complex.I*(θ:ℂ)))) =
      ((Real.sqrt (2*t) ^ w.length : ℝ):ℂ) *
        (if displacement w = 0 then 1 else 0) := by
    rw [mul_left_comm, angular_integer_integral]
  have ho (t : ℝ) : ((2*Real.pi:ℝ):ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..(2*Real.pi),
         ((Real.sqrt (2*t) ^ w.length : ℝ):ℂ) *
           Complex.exp ((displacement w:ℂ)*Complex.I*(θ:ℂ))) = ((Real.sqrt (2*t) ^ w.length : ℝ):ℂ) * (if displacement w = 0 then 1 else 0) := by
    rw [intervalIntegral.integral_const_mul]
    exact h t
  simp_rw [ho]
  by_cases hb : displacement w = 0
  · simp only [hb, if_true, mul_one, radialMoment, intervalIntegral,
      integral_complex_ofReal, Complex.ofReal_sub]
  · simp [hb]

theorem displacement_append (w v : List Bool) :
    displacement (w ++ v) = displacement w + displacement v := by
  induction w with
  | nil => simp [displacement]
  | cons p w ih => simp [displacement,ih,add_assoc]

theorem diskWord_append (w v : List Bool) (t θ : ℝ) :
    diskWord (w ++ v) t θ = diskWord w t θ * diskWord v t θ := by
  simp only [diskWord,List.length_append,pow_add,Complex.ofReal_mul,displacement_append,
    Int.cast_add,add_mul,Complex.exp_add]
  ring


noncomputable def tayDiskGram (m : ℕ) (a L t θ : ℝ) : ℂ :=
  ∑ k : Fin m, ∑ l : Fin m, infinitePairCoeff a L k.val l.val * diskWord (pairWord k l) t θ

theorem tayDiskGram_pow (m p : ℕ) (a L t θ : ℝ) :
    tayDiskGram m a L t θ ^ p = ∑ j : TaylorIndex m p,
      TaylorIndex.weight (infinitePairCoeff a L) p j * diskWord (TaylorIndex.word p j) t θ := by
  induction p with
  | zero =>
    change _ = ∑ j : Unit, TaylorIndex.weight (infinitePairCoeff a L) 0 j *
      diskWord (TaylorIndex.word 0 j) t θ
    simp [TaylorIndex.weight,TaylorIndex.word,diskWord,displacement]
  | succ p ih =>
    change _ = ∑ j : (Fin m × Fin m) × TaylorIndex m p,
       TaylorIndex.weight (infinitePairCoeff a L) (p+1) j * diskWord (TaylorIndex.word (p+1) j) t θ
    rw [pow_succ', ih]
    unfold tayDiskGram
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, TaylorIndex.weight, TaylorIndex.word, diskWord_append,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    ring

open MeasureTheory in
theorem diskMean_wordLinear {ι : Type*} [Fintype ι] (a : ι → ℂ) (w : ι → List Bool) :
    diskMean (fun t θ => ∑ j, a j * diskWord (w j) t θ) = ∑ j, a j * moment (w j) := by
  have hθ (j : ι) (t : ℝ) : IntervalIntegrable
      (fun θ => a j * diskWord (w j) t θ) volume 0 (2*Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold diskWord
    exact continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have ht (j : ι) : IntervalIntegrable (fun t => ((2*Real.pi:ℝ):ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..2*Real.pi, a j * diskWord (w j) t θ)) volume 0 1 := by
    simp_rw [diskWord,← mul_assoc, intervalIntegral.integral_const_mul]
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((continuous_const.mul
      (Complex.continuous_ofReal.comp (by fun_prop))).mul continuous_const)
  have hsum (t : ℝ) : (∫ θ in (0:ℝ)..(2*Real.pi), ∑ j, a j * diskWord (w j) t θ) =
      ∑ j, ∫ θ in (0:ℝ)..(2*Real.pi), a j * diskWord (w j) t θ := by
    exact intervalIntegral.integral_finset_sum (fun j _ => hθ j t)
  unfold diskMean
  simp_rw [hsum, Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun j _ => ht j)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [intervalIntegral.integral_const_mul, mul_left_comm ((↑(2*Real.pi):ℂ)⁻¹) (a j)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact diskMean_word (w j)

open Matrix Filter in
theorem tayGram_power_trace_disk (m p : ℕ) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => (tayGram n m a L ^ p).trace/(n:ℂ)) atTop
      (𝓝 (diskMean (fun t θ => tayDiskGram m a L t θ ^ p))) := by
  simp_rw [tayDiskGram_pow]
  rw [diskMean_wordLinear]
  exact tayGram_power_trace_limit m p a L ha hL

#print axioms diskMean_word
#print axioms tayGram_power_trace_disk
end GinibreWall
