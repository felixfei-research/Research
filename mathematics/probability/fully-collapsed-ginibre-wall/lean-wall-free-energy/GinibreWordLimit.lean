import GinibreWord
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace GinibreWall
open Filter Set Matrix
open scoped Topology BigOperators

/-- Real weight of the actual cut-off path. -/
noncomputable def realWordWeight (n : ℕ) (i : ℤ) : List Bool → ℝ
  | [] => 1
  | b :: w =>
    let j := i + step b
    if 0 ≤ j ∧ j < n then
      Real.sqrt (2 * (max i j : ℤ) / n) * realWordWeight n j w
    else 0

theorem realWordWeight_cast (n : ℕ) (i : ℤ) (w : List Bool) :
    (realWordWeight n i w : ℂ) = wordWeight n i w := by
  induction w generalizing i with
  | nil => simp [realWordWeight, wordWeight]
  | cons b w ih =>
    simp only [realWordWeight, wordWeight]
    split <;> simp [ih]

theorem realWordWeight_nonneg (n : ℕ) (i : ℤ) (w : List Bool) :
    0 ≤ realWordWeight n i w := by
  induction w generalizing i with
  | nil => simp [realWordWeight]
  | cons b w ih =>
    simp only [realWordWeight]
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) (ih _)
    · rfl

theorem step_abs_le (b : Bool) : |step b| ≤ 1 := by cases b <;> norm_num [step]

/-- In the interior, compare every actual factor of a cut-off word to the fixed
levels a and b, with exactly the margin needed for the rest of the word. -/
theorem realWordWeight_interior (n : ℕ) (i a b : ℤ) (w : List Bool)
    (ha : 0 ≤ a) (hb : b < n)
    (hl : a + (w.length : ℤ) ≤ i) (hu : i + (w.length : ℤ) ≤ b) :
    Real.sqrt (2 * (a:ℝ) / n)^w.length ≤ realWordWeight n i w ∧
    realWordWeight n i w ≤ Real.sqrt (2 * (b:ℝ) / n)^w.length := by
  induction w generalizing i with
  | nil => simp [realWordWeight]
  | cons p w ih =>
    let j := i + step p
    have hn : (0:ℝ) < n := by
      have : 0 < n := by
        simp only [List.length_cons, Nat.cast_succ] at hl hu
        omega
      exact_mod_cast this
    simp only [List.length_cons, Nat.cast_succ] at hl hu
    have hj : a + (w.length : ℤ) ≤ j ∧ j + (w.length : ℤ) ≤ b := by
      dsimp [j]
      have hs := abs_le.mp (step_abs_le p)
      omega
    have hgood : 0 ≤ j ∧ j < n := by omega
    have hmax : a ≤ max i j ∧ max i j ≤ b := by
      exact ⟨le_max_of_le_left (by omega), max_le (by omega) (by omega)⟩
    have hlow : Real.sqrt (2 * (a:ℝ) / n) ≤ Real.sqrt (2*(max i j:ℤ)/n) := by
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hmax.1) (by norm_num)) hn.le)
    have hhi : Real.sqrt (2*(max i j:ℤ)/n) ≤ Real.sqrt (2 * (b:ℝ) / n) := by
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hmax.2) (by norm_num)) hn.le)
    have hind := ih j hj.1 hj.2
    change _ ≤ (if 0 ≤ j ∧ j < n then _ else 0) ∧ (if 0 ≤ j ∧ j < n then _ else 0) ≤ _
    rw [if_pos hgood]
    simp only [List.length_cons, pow_succ']
    exact ⟨mul_le_mul hlow hind.1 (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _),
      mul_le_mul hhi hind.2 (realWordWeight_nonneg n j w) (Real.sqrt_nonneg _)⟩

theorem realWordWeight_global (n : ℕ) (i : ℤ) (w : List Bool)
    (hi : 0 ≤ i ∧ i < n) : realWordWeight n i w ≤ (Real.sqrt 2)^w.length := by
  induction w generalizing i with
  | nil => simp [realWordWeight]
  | cons p w ih =>
    let j := i + step p
    have hn : (0:ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    change (if 0 ≤ j ∧ j < n then _ else 0) ≤ _
    split
    · rename_i hj
      have hmax : max i j ≤ n := max_le (by omega) (by omega)
      have hs : Real.sqrt (2*(max i j:ℤ)/n) ≤ Real.sqrt 2 := by
        apply Real.sqrt_le_sqrt
        exact (div_le_iff₀ hn).2 (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hmax) (by norm_num))
      rw [List.length_cons, pow_succ']
      exact mul_le_mul hs (ih _ hj) (realWordWeight_nonneg n _ _) (Real.sqrt_nonneg _)
    · positivity


noncomputable def radialSample (n l k : ℕ) : ℝ := (Real.sqrt (2 * (k:ℝ) / n))^l

theorem radialSample_bounds (n l k : ℕ) (hk : k ≤ n) :
    0 ≤ radialSample n l k ∧ radialSample n l k ≤ (Real.sqrt 2)^l := by
  constructor
  · exact pow_nonneg (Real.sqrt_nonneg _) _
  · apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    by_cases hn : n = 0
    · simp [hn]
    · apply (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero hn)).2
      gcongr

private theorem sum_range_bound (f : ℕ → ℝ) (m : ℕ) (A : ℝ)
    (h : ∀ k < m, f k ≤ A) : (∑ k ∈ Finset.range m, f k) ≤ (m:ℝ) * A := by
  calc
    _ ≤ ∑ _k ∈ Finset.range m, A := Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
    _ = _ := by simp

/-- Boundary levels cost only 2ℓ terms for a word of length ℓ. All other
true finite word weights lie between shifted radial-grid samples. -/
theorem radial_grid_word_error (n : ℕ) (w : List Bool) (hn : 2*w.length ≤ n) :
    |(∑ k ∈ Finset.range n, realWordWeight n (k:ℤ) w) -
        ∑ k ∈ Finset.range n, radialSample n w.length k| ≤
      (2*w.length:ℝ) * (Real.sqrt 2)^w.length := by
  let l := w.length
  let m := n - 2*l
  let f := radialSample n l
  let g : ℕ → ℝ := fun k => realWordWeight n k w
  let A := (Real.sqrt 2)^l
  have hn' : l + m + l = n := by dsimp [l,m]; omega
  have hn'' : 2*l + m = n := by omega
  have hn''' : m + 2*l = n := by omega
  have hf (k : ℕ) (hkn : k < n) : 0 ≤ f k ∧ f k ≤ A :=
    radialSample_bounds n l k (le_of_lt hkn)
  have hg (k : ℕ) (hkn : k < n) : 0 ≤ g k ∧ g k ≤ A :=
    ⟨realWordWeight_nonneg _ _ _, realWordWeight_global _ _ _ (by omega)⟩
  have hm (k : ℕ) (hk : k < m) : f k ≤ g (l+k) ∧ g (l+k) ≤ f (2*l+k) := by
    have h := realWordWeight_interior n ((l+k:ℕ):ℤ) (k:ℤ) ((2*l+k:ℕ):ℤ) w
      (by omega) (by omega) (by dsimp [l]; push_cast; omega) (by dsimp [l]; push_cast; omega)
    simpa [f,g,l,radialSample] using h
  have hgs :
      (∑ k ∈ Finset.range n, g k) = (∑ k ∈ Finset.range l, g k) +
        (∑ k ∈ Finset.range m, g (l+k)) + (∑ k ∈ Finset.range l, g (l+m+k)) := by
    conv_lhs => rw [← hn', Finset.sum_range_add, Finset.sum_range_add]
  have hfsL : (∑ k ∈ Finset.range n, f k) =
      (∑ k ∈ Finset.range m, f k) + (∑ k ∈ Finset.range (2*l), f (m+k)) := by
    conv_lhs => rw [← hn''', Finset.sum_range_add]
  have hfsU : (∑ k ∈ Finset.range n, f k) =
      (∑ k ∈ Finset.range (2*l), f k) + (∑ k ∈ Finset.range m, f (2*l+k)) := by
    conv_lhs => rw [← hn'', Finset.sum_range_add]
  change |(∑ k ∈ Finset.range n, g k) - ∑ k ∈ Finset.range n, f k| ≤
    (2*(l:ℝ))*A
  have hg0 : 0 ≤ ∑ k ∈ Finset.range l, g k :=
    Finset.sum_nonneg (fun k hk => (hg k (by have := Finset.mem_range.mp hk; omega)).1)
  have hg1 : 0 ≤ ∑ k ∈ Finset.range l, g (l+m+k) :=
    Finset.sum_nonneg (fun k hk => (hg _ (by have := Finset.mem_range.mp hk; omega)).1)
  have hg0' := sum_range_bound g l A (fun k hk => (hg k (by omega)).2)
  have hg1' := sum_range_bound (fun k => g (l+m+k)) l A
    (fun k hk => (hg _ (by omega)).2)
  have hf0 : 0 ≤ ∑ k ∈ Finset.range (2*l), f k :=
    Finset.sum_nonneg (fun k hk => (hf k (by have := Finset.mem_range.mp hk; omega)).1)
  have hf1' := sum_range_bound (fun k => f (m+k)) (2*l) A
    (fun k hk => (hf _ (by omega)).2)
  push_cast at hf1'
  have hM1 := Finset.sum_le_sum (s := Finset.range m) (fun k hk => (hm k (Finset.mem_range.mp hk)).1)
  have hM2 := Finset.sum_le_sum (s := Finset.range m) (fun k hk => (hm k (Finset.mem_range.mp hk)).2)
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [hgs,hfsL]; linarith
  · rw [hgs,hfsU]; linarith


noncomputable def radialMoment (l : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, (Real.sqrt (2*t))^l

theorem radial_grid_error (n l : ℕ) (hn : 0 < n) :
    |((∑ k ∈ Finset.range n, radialSample n l k) / n) - radialMoment l| ≤
      (Real.sqrt 2)^l / n := by
  let g : ℝ → ℝ := fun x => (Real.sqrt (2*x/n))^l
  have hgn : Monotone g := fun x y h => by
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hL : (∑ k ∈ Finset.range n, g k) ≤ ∫ x in (0:ℝ)..n, g x := by
    simpa only [zero_add] using
      (MonotoneOn.sum_le_integral (x₀ := (0:ℝ)) (a := n) (hgn.monotoneOn _))
  have hU : (∫ x in (0:ℝ)..n, g x) ≤ ∑ k ∈ Finset.range n, g ((k+1:ℕ):ℝ) := by
    simpa only [zero_add] using
      (MonotoneOn.integral_le_sum (x₀ := (0:ℝ)) (a := n) (hgn.monotoneOn _))
  have hI : (∫ x in (0:ℝ)..n, g x) = (n:ℝ) * radialMoment l := by
    have e := intervalIntegral.integral_comp_div (f := fun x:ℝ => (Real.sqrt (2*x))^l)
      (a := (0:ℝ)) (b := (n:ℝ)) hnR.ne'
    simpa [g, radialMoment, hnR.ne', mul_div_assoc] using e
  have hS : (∑ k ∈ Finset.range n, g ((k+1:ℕ):ℝ)) ≤
      (∑ k ∈ Finset.range n, g k) + (Real.sqrt 2)^l := by
    have he : (∑ k ∈ Finset.range n, g ((k+1:ℕ):ℝ)) + g 0 =
        (∑ k ∈ Finset.range n, g k) + g n := by
      simpa only [Nat.cast_zero] using
        ((Finset.sum_range_succ' (fun k : ℕ => g k) n).symm.trans
          (Finset.sum_range_succ (fun k : ℕ => g k) n))
    have h0 : 0 ≤ g 0 := by unfold g; positivity
    have hN : g n = (Real.sqrt 2)^l := by
      dsimp [g]
      rw [mul_div_assoc, div_self hnR.ne', mul_one]
    linarith
  rw [hI] at hL hU
  have hU' := hU.trans hS
  change |(∑ k ∈ Finset.range n, g k) / n - radialMoment l| ≤ _
  have hd : (∑ k ∈ Finset.range n, g k) / (n:ℝ) - radialMoment l =
      ((∑ k ∈ Finset.range n, g k) - (n:ℝ)*radialMoment l) / n := by
    field_simp
  rw [hd, abs_div, abs_of_pos hnR, div_le_div_iff_of_pos_right hnR]
  rw [abs_le]
  constructor <;> linarith

theorem radialMoment_limit (l : ℕ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, radialSample n l k) / n)
      atTop (𝓝 (radialMoment l)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _
    (tendsto_const_div_atTop_nhds_zero_nat ((Real.sqrt 2)^l))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simpa only [Real.norm_eq_abs] using radial_grid_error n l (by omega)

theorem realWordTrace_limit (w : List Bool) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, realWordWeight n (k:ℤ) w) / n)
      atTop (𝓝 (radialMoment w.length)) := by
  let A : ℕ → ℝ := fun n => (∑ k ∈ Finset.range n, realWordWeight n (k:ℤ) w) / n
  let B : ℕ → ℝ := fun n => (∑ k ∈ Finset.range n, radialSample n w.length k) / n
  have hdiff : Tendsto (fun n => A n - B n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) _
      (tendsto_const_div_atTop_nhds_zero_nat ((2*w.length:ℝ)*(Real.sqrt 2)^w.length))
    filter_upwards [eventually_ge_atTop (max 1 (2*w.length))] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [A,B]
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    exact radial_grid_word_error n w (by omega)
  convert hdiff.add (radialMoment_limit w.length) using 1
  · ext n; dsimp [A,B]; ring
  · simp

/-- Every fixed word in the exact Hermite shift and its adjoint has the
normalized trace limit asserted in the finite Ginibre free-energy proof.
The radial integral is the balanced disk moment. -/
theorem shiftWord_trace_limit (w : List Bool) :
    Tendsto (fun n : ℕ => (shiftWord n w).trace.re / n) atTop
      (𝓝 (if displacement w = 0 then radialMoment w.length else 0)) := by
  by_cases hb : displacement w = 0
  · rw [if_pos hb]
    convert realWordTrace_limit w using 1
    funext n
    rw [shiftWord_trace_of_balanced _ _ hb, Complex.re_sum,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (wordWeight n (k:ℤ) w).re)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [← realWordWeight_cast, Complex.ofReal_re]
  · rw [if_neg hb]
    simpa [shiftWord_trace_of_unbalanced _ _ hb] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

#print axioms radial_grid_word_error
#print axioms shiftWord_trace_limit
end GinibreWall
