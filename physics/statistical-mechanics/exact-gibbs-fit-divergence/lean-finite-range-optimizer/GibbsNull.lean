import GibbsCyclic
open scoped BigOperators
open Filter Set
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
theorem logPartition_path_compare (s t : E → V) (hs : Function.Surjective s)
    (q : E → ℝ) (hq : Flow s t q) (f g : E → ℝ) (C : ℝ) (n : ℕ)
    (hd : ∀ w : Path s t n, (∑ i, g (w.val i)) - (∑ i, f (w.val i)) ≤ C) :
    logPartition s t f n ≤ logPartition s t g n + C := by
  classical
  have hterm (w : Path s t n) : Real.exp (-(∑ i, f (w.val i))) ≤
      Real.exp C * Real.exp (-(∑ i, g (w.val i))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hd w]
  unfold logPartition
  have hp := path_sum_pos s t g hs q hq n
  rw [add_comm, ← Real.log_exp C, ← Real.log_mul (Real.exp_pos _).ne' hp.ne']
  apply Real.log_le_log (path_sum_pos s t f hs q hq n)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun w _ => hterm w)
namespace Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
theorem binary_path_null_bound (h : (Fin (k+1) → Bool) → ℝ)
    (μ : ℝ) (hn : ∀ p, Flow S T p → mean p h = μ) (n : ℕ)
    (w : Path S T n) (hn₀ : n ≠ 0) :
    |(∑ i, h (w.val i)) - (n:ℝ)*μ| ≤ (k:ℝ) * (|μ| + ‖h‖) := by
  cases n with
  | zero => exact (hn₀ rfl).elim
  | succ n =>
    simpa only [word_path_inv] using finite_open_null_bound (pathToWord w) h μ hn

theorem pressure_add_flow_constant (q : (Fin (k+1) → Bool) → ℝ) (hq : Flow S T q)
    (f h : (Fin (k+1) → Bool) → ℝ) (μ : ℝ)
    (hn : ∀ p, Flow S T p → mean p h = μ) :
    pressure S T (source_surjective k) q hq (f+h) =
      pressure S T (source_surjective k) q hq f - μ := by
  let C : ℝ := (k:ℝ)*(|μ|+‖h‖)
  let lp := logPartition S T
  let P := pressure S T (source_surjective k) q hq
  have hcmp (n : ℕ) (hn₀ : n ≠ 0) :
      lp (f+h) n ≤ lp f n - (n:ℝ)*μ + C ∧
      lp f n ≤ lp (f+h) n + (n:ℝ)*μ + C := by
    constructor
    · have he := logPartition_path_compare S T (source_surjective k) q hq
        (f+h) f (-(n:ℝ)*μ+C) n
        (fun w => by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          have hb := (abs_le.mp (binary_path_null_bound h μ hn n w hn₀)).1
          dsimp [C]; linarith)
      dsimp [lp]
      linarith
    · have he := logPartition_path_compare S T (source_surjective k) q hq
        f (f+h) ((n:ℝ)*μ+C) n
        (fun w => by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          have hb := (abs_le.mp (binary_path_null_bound h μ hn n w hn₀)).2
          dsimp [C]; linarith)
      dsimp [lp]
      linarith
  have hC : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hP (g) : Tendsto (fun n : ℕ => lp g n / n) atTop (nhds (P g)) :=
    pressure_tendsto S T (source_surjective k) q hq g
  have h₁ : P (f+h) ≤ P f - μ + 0 := by
    apply le_of_tendsto_of_tendsto (hP _) (((hP _).sub tendsto_const_nhds).add hC)
    filter_upwards [eventually_ne_atTop 0] with n hn₀
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn₀
    have he := (hcmp n hn₀).1
    apply (div_le_iff₀ hn').2
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne', mul_comm μ]
    exact he
  have h₂ : P f ≤ P (f+h) + μ + 0 := by
    apply le_of_tendsto_of_tendsto (hP _) (((hP _).add tendsto_const_nhds).add hC)
    filter_upwards [eventually_ne_atTop 0] with n hn₀
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn₀
    have he := (hcmp n hn₀).2
    apply (div_le_iff₀ hn').2
    rw [add_mul, add_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne', mul_comm μ]
    exact he
  change P (f+h) = P f - μ
  linarith
end Binary
end GibbsFit
