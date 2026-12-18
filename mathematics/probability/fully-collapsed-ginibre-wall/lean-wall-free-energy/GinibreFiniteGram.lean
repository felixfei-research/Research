import GinibreComplexMoment
import GinibreExponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Matrix Set MeasureTheory Filter
open scoped Topology BigOperators

namespace GinibreWall

noncomputable def packedWord (ls : List (ℂ × List Bool)) : List Bool :=
  ls.flatMap Prod.snd

theorem shiftWord_replicate (n : ℕ) (p : Bool) (k : ℕ) :
    shiftWord n (List.replicate k p) = letter n p ^ k := by
  induction k with
  | zero => simp [shiftWord]
  | succ k ih => simp [List.replicate_succ,shiftWord,ih,pow_succ']

noncomputable def tay (n m : ℕ) (u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ k : Fin m, coeff u k.val • shift n ^ k.val

/-- True finite Taylor Gram on the fixed wall-distance interval. -/
noncomputable def tayGram (n m : ℕ) (a L : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∫ u in 0..L, ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) *
    ((tay n m u).conjTranspose * tay n m u) i j

def pairWord {m : ℕ} (k l : Fin m) : List Bool :=
  List.replicate k.val false ++ List.replicate l.val true

noncomputable def pairCoeff (n : ℕ) (a L : ℝ) (k l : ℕ) : ℂ :=
  ∫ u in 0..L, ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) * star (coeff u k) * coeff u l

private theorem integral_double_finset (m : ℕ) (L : ℝ) (F : Fin m → Fin m → ℝ → ℂ)
    (h : ∀ k l, IntervalIntegrable (F k l) volume 0 L) :
    (∫ u in (0:ℝ)..L, ∑ k : Fin m, ∑ l : Fin m, F k l u) =
       ∑ k : Fin m, ∑ l : Fin m, ∫ u in (0:ℝ)..L, F k l u := by
  have H (k : Fin m) : IntervalIntegrable (fun u => ∑ l : Fin m, F k l u) volume 0 L :=
    by
      rw [show (fun u => ∑ l : Fin m, F k l u) = ∑ l : Fin m, F k l by
        funext u
        simp only [Finset.sum_apply]]
      exact IntervalIntegrable.sum (f := F k) Finset.univ (fun l _ => h k l)
  calc
    _ = ∑ k : Fin m, ∫ u in (0:ℝ)..L, ∑ l : Fin m, F k l u :=
      intervalIntegral.integral_finset_sum (s := Finset.univ) (f := fun k u => ∑ l : Fin m, F k l u) (fun k _ => H k)
    _ = _ := Finset.sum_congr rfl (fun k _ =>
      intervalIntegral.integral_finset_sum (s := Finset.univ) (f := F k) (fun l _ => h k l))

set_option maxHeartbeats 600000 in
theorem tayGram_expand (n m : ℕ) (a L : ℝ) :
    tayGram n m a L =
      ∑ k : Fin m, ∑ l : Fin m, pairCoeff n a L k.val l.val • shiftWord n (pairWord k l) := by
  have ht (u : ℝ) : (tay n m u).conjTranspose * tay n m u =
      ∑ k : Fin m, ∑ l : Fin m, (star (coeff u k.val) * coeff u l.val) • shiftWord n (pairWord k l) := by
    unfold tay
    simp_rw [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pairWord,shiftWord_append,shiftWord_replicate,letter]
    rfl
  have hint (k l : Fin m) (z : ℂ) : IntervalIntegrable
      (fun u : ℝ => ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) * star (coeff u k.val) * coeff u l.val * z)
      volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold coeff
    exact (((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_star.comp (by fun_prop))).mul (by fun_prop)).mul continuous_const
  ext i j
  unfold tayGram
  simp_rw [ht, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← mul_assoc]
  let F (k l : Fin m) (u : ℝ) := ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) *
    star (coeff u k.val) * coeff u l.val * shiftWord n (pairWord k l) i j
  have hf (k l : Fin m) : IntervalIntegrable (F k l) volume 0 L := hint k l _
  change (∫ u in (0:ℝ)..L, ∑ k : Fin m, ∑ l : Fin m, F k l u) = _
  calc
    _ = ∑ k : Fin m, ∑ l : Fin m, ∫ u in (0:ℝ)..L, F k l u := integral_double_finset m L F hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      unfold F
      rw [intervalIntegral.integral_mul_const]
      rfl


noncomputable def infinitePairCoeff (a L : ℝ) (k l : ℕ) : ℂ :=
  ∫ u in 0..L, ((Real.exp (-2*a*u):ℝ):ℂ) * star (coeff u k) * coeff u l

theorem coeff_norm (u : ℝ) (k : ℕ) : ‖coeff u k‖ = |u|^k/(k.factorial : ℝ) := by
  unfold coeff
  rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]

theorem pairCoeff_tendsto (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) (k l : ℕ) :
    Tendsto (fun n : ℕ => pairCoeff n a L k l) atTop (𝓝 (infinitePairCoeff a L k l)) := by
  unfold pairCoeff infinitePairCoeff
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L^k*L^l)
  · apply Eventually.of_forall
    intro n
    apply Continuous.aestronglyMeasurable
    unfold coeff
    exact (((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_star.comp (by fun_prop))).mul (by fun_prop))
  · apply Eventually.of_forall
    intro n
    filter_upwards with u hu
    rw [uIoc_of_le hL] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hE : Real.exp (-2*a*u-u^2/n) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hp : 0 ≤ 2*a*u := by positivity
      have hq : 0 ≤ u^2/(n:ℝ) := by positivity
      linarith
    have hb (j : ℕ) : ‖coeff u j‖ ≤ L^j := by
      rw [coeff_norm, abs_of_nonneg hu0]
      apply (div_le_iff₀ (show (0:ℝ) < j.factorial by exact_mod_cast Nat.factorial_pos j)).2
      calc
        _ ≤ L^j := pow_le_pow_left₀ hu0 hu.2 _
        _ ≤ L^j * (j.factorial:ℝ) := le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_star]
    calc
      _ ≤ (1:ℝ)*L^k*L^l := mul_le_mul
        (mul_le_mul hE (hb k) (norm_nonneg _) (by norm_num)) (hb l) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · exact intervalIntegrable_const
  · filter_upwards with u hu
    have h0 := tendsto_const_div_atTop_nhds_zero_nat (u^2)
    have h1 : Tendsto (fun n : ℕ => -2*a*u-u^2/n) atTop (𝓝 (-2*a*u)) := by
      simpa using tendsto_const_nhds.sub h0
    exact (((Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp h1)).mul tendsto_const_nhds).mul tendsto_const_nhds


def TaylorIndex (m : ℕ) : ℕ → Type
  | 0 => Unit
  | p+1 => (Fin m × Fin m) × TaylorIndex m p

instance taylorIndexFinite (m p : ℕ) : Fintype (TaylorIndex m p) := by
  induction p with
  | zero => change Fintype Unit; infer_instance
  | succ p ih =>
    change Fintype ((Fin m × Fin m) × TaylorIndex m p)
    letI : Fintype (TaylorIndex m p) := ih
    infer_instance

def TaylorIndex.word {m : ℕ} : (p : ℕ) → TaylorIndex m p → List Bool
  | 0, _ => []
  | p+1, ⟨⟨k,l⟩,j⟩ => pairWord k l ++ TaylorIndex.word p j

noncomputable def TaylorIndex.weight {m : ℕ} (C : ℕ → ℕ → ℂ) :
    (p : ℕ) → TaylorIndex m p → ℂ
  | 0, _ => 1
  | p+1, ⟨⟨k,l⟩,j⟩ => C k.val l.val * TaylorIndex.weight C p j

theorem tayGram_pow_expand (n m p : ℕ) (a L : ℝ) :
    tayGram n m a L ^ p =
       ∑ j : TaylorIndex m p,
         TaylorIndex.weight (pairCoeff n a L) p j • shiftWord n (TaylorIndex.word p j) := by
  induction p with
  | zero =>
    change _ = ∑ j : Unit, TaylorIndex.weight (pairCoeff n a L) 0 j •
      shiftWord n (TaylorIndex.word 0 j)
    simp [TaylorIndex.weight,TaylorIndex.word,shiftWord]
  | succ p ih =>
    change _ = ∑ j : (Fin m × Fin m) × TaylorIndex m p,
       TaylorIndex.weight (pairCoeff n a L) (p+1) j • shiftWord n (TaylorIndex.word (p+1) j)
    rw [pow_succ', ih, tayGram_expand n m a L]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, TaylorIndex.weight, TaylorIndex.word, shiftWord_append,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem TaylorIndex.weight_tendsto {m : ℕ} (p : ℕ) (J : TaylorIndex m p) (a L : ℝ)
    (ha : 0 ≤ a) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => TaylorIndex.weight (pairCoeff n a L) p J) atTop
      (𝓝 (TaylorIndex.weight (infinitePairCoeff a L) p J)) := by
  induction p with
  | zero => exact tendsto_const_nhds
  | succ p hp =>
    obtain ⟨⟨k,l⟩,j⟩ := J
    exact (pairCoeff_tendsto a L ha hL k.val l.val).mul (hp j)

/-- Every power of the actual fixed-degree, fixed-wall-distance Taylor Gram
has the stated finite-word moment limit. Both cutoffs are fixed here. -/
theorem tayGram_power_trace_limit (m p : ℕ) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => (tayGram n m a L ^ p).trace/(n:ℂ)) atTop
      (𝓝 (∑ j : TaylorIndex m p,
        TaylorIndex.weight (infinitePairCoeff a L) p j * moment (TaylorIndex.word p j))) := by
  simp_rw [tayGram_pow_expand]
  exact finite_word_trace_limit (TaylorIndex.word p) (fun j n => TaylorIndex.weight (pairCoeff n a L) p j)
    (TaylorIndex.weight (infinitePairCoeff a L) p) (fun j => TaylorIndex.weight_tendsto p j a L ha hL)

#print axioms tayGram_expand
#print axioms pairCoeff_tendsto
#print axioms tayGram_power_trace_limit
end GinibreWall
