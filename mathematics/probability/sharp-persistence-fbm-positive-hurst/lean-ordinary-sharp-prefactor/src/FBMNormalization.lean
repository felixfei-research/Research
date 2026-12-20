import FBMState
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact positive-Hurst coefficient normalizations feeding the infinite causal
aggregate and its two whitened coordinates. No Gaussian path-law claim. -/

noncomputable section
open Filter
open scoped Topology

namespace PositiveHurstFBM

theorem binomTail_zero (H : ℝ) : binomTail H 0 = H * (2 * H - 1) / 2 := by
  norm_num [binomTail, Finset.prod_range_succ, Nat.factorial_succ]
  ring

theorem binomTail_succ_mul (H : ℝ) (n : ℕ) :
    ((n : ℝ) + 3) * binomTail H (n+1) =
    ((n : ℝ) + 2 - 2*H) * binomTail H n := by
  unfold binomTail
  have hex : n + 1 + 2 = (n + 2) + 1 := by omega
  rw [hex, pow_succ, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hf : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 2 + 1 ≠ 0 := by positivity
  field_simp [hf, hn]
  ring

theorem binomTail_pos_of_hurst (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) (n : ℕ) :
    0 < binomTail H n := by
  induction n with
  | zero =>
    have h1 : 0 < H := by linarith
    have h2 : 0 < 2*H - 1 := by linarith
    rw [binomTail_zero]
    positivity
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 3 := by positivity
    have hd : 0 < (n : ℝ) + 2 - 2*H := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    apply (mul_pos_iff_of_pos_left hn).mp
    rw [binomTail_succ_mul]
    exact mul_pos hd ih

def massA (H : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 2) * binomTail H n
def massC (H : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * massA H n

theorem massA_succ (H : ℝ) (n : ℕ) :
    massA H (n+1) = ((n : ℝ) + 2 - 2 * H) * binomTail H n := by
  unfold massA
  push_cast
  have hn : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  rw [hn, binomTail_succ_mul]

theorem massA_drop (H : ℝ) (n : ℕ) :
    massA H n - massA H (n+1) = 2*H * binomTail H n := by
  rw [massA_succ, massA]
  ring

theorem massC_drop (H : ℝ) (n : ℕ) :
    massC H n - massC H (n+1) = (2*H-1) * massA H n := by
  unfold massC
  rw [massA_succ]
  simp only [massA, Nat.cast_add, Nat.cast_one]
  ring

theorem massA_pos (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) (n : ℕ) :
    0 < massA H n := by
  unfold massA
  exact mul_pos (by positivity) (binomTail_pos_of_hurst H hH1 hH2 n)

theorem massC_pos (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) (n : ℕ) :
    0 < massC H n := by
  unfold massC
  exact mul_pos (by positivity) (massA_pos H hH1 hH2 n)

theorem finite_massA (H : ℝ) (N : ℕ) :
    (2*H-1) * (∑ n ∈ Finset.range N, massA H n) = massC H 0 - massC H N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← massC_drop]
    ring

theorem finite_binomTail (H : ℝ) (N : ℕ) :
    (2*H) * (∑ n ∈ Finset.range N, binomTail H n) = massA H 0 - massA H N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← massA_drop]
    ring

theorem summable_massA (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) :
    Summable (massA H) := by
  have hp : 0 < 2*H - 1 := by linarith
  refine summable_of_sum_range_le (c := massC H 0 / (2*H-1))
    (fun n ↦ (massA_pos H hH1 hH2 n).le) fun N ↦ ?_
  apply (le_div_iff₀ hp).2
  rw [mul_comm, finite_massA]
  exact sub_le_self _ (massC_pos H hH1 hH2 N).le

theorem summable_binomTail (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) :
    Summable (binomTail H) :=
  Summable.of_nonneg_of_le (fun n ↦ (binomTail_pos_of_hurst H hH1 hH2 n).le)
    (fun n ↦ by
      unfold massA
      exact le_mul_of_one_le_left (binomTail_pos_of_hurst H hH1 hH2 n).le
        (by linarith [Nat.cast_nonneg (α := ℝ) n])) (summable_massA H hH1 hH2)

theorem tendsto_massC_zero (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) :
    Tendsto (massC H) atTop (𝓝 0) := by
  have ha : Antitone (massC H) := antitone_nat_of_succ_le fun n ↦ by
    have hnp : 0 ≤ (2*H-1) * massA H n :=
      mul_nonneg (by linarith) (massA_pos H hH1 hH2 n).le
    rwa [← massC_drop, sub_nonneg] at hnp
  have hb : BddBelow (Set.range (massC H)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (massC_pos H hH1 hH2 i).le
  have hc := tendsto_atTop_ciInf ha hb
  set b : ℝ := ⨅ n, massC H n with hbDef
  have hb0 : 0 ≤ b := le_ciInf fun i ↦ (massC_pos H hH1 hH2 i).le
  have hbEq : b = 0 := by
    by_contra hne
    have hpos : 0 < b := lt_of_le_of_ne hb0 (fun he ↦ hne he.symm)
    have hs : Summable (fun n : ℕ ↦ b / ((n : ℝ) + 1)) :=
      Summable.of_nonneg_of_le (fun n ↦ div_nonneg hb0 (by positivity)) (fun n ↦ by
        have h : b ≤ massC H n := ciInf_le hb n
        exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2 (by simpa [massC, mul_comm] using h))
        (summable_massA H hH1 hH2)
    have hn : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      convert hs.mul_left (1 / b) using 1
      ext n
      field_simp [hpos.ne']
    apply Real.not_summable_one_div_natCast
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one] using hn)
  change Tendsto (massC H) atTop (𝓝 b) at hc
  rwa [hbEq] at hc

theorem tsum_massA (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) :
    (∑' n, massA H n) = H := by
  have hleft := (summable_massA H hH1 hH2).hasSum.tendsto_sum_nat.const_mul (2*H-1)
  have hright : Tendsto (fun N : ℕ ↦ massC H 0 - massC H N) atTop (𝓝 (massC H 0 - 0)) :=
    tendsto_const_nhds.sub (tendsto_massC_zero H hH1 hH2)
  have heq : (2*H-1) * (∑' n, massA H n) = massC H 0 - 0 := by
    refine tendsto_nhds_unique hleft ?_
    simpa only [finite_massA] using hright
  have h0 : massC H 0 - 0 = (2*H-1)*H := by
    simp [massC, massA, binomTail_zero]
    ring
  exact mul_left_cancel₀ (by linarith : 2*H-1 ≠ 0) (heq.trans h0)

theorem tsum_binomTail (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) :
    (∑' n, binomTail H n) = (2*H-1)/2 := by
  have hleft := (summable_binomTail H hH1 hH2).hasSum.tendsto_sum_nat.const_mul (2*H)
  have hright : Tendsto (fun N : ℕ ↦ massA H 0 - massA H N) atTop (𝓝 (massA H 0 - 0)) :=
    tendsto_const_nhds.sub (summable_massA H hH1 hH2).tendsto_atTop_zero
  have heq : (2*H) * (∑' n, binomTail H n) = massA H 0 - 0 := by
    refine tendsto_nhds_unique hleft ?_
    simpa only [finite_binomTail] using hright
  have h0 : massA H 0 - 0 = (2*H)*((2*H-1)/2) := by
    simp [massA, binomTail_zero]
    ring
  exact mul_left_cancel₀ (by linarith : 2*H ≠ 0) (heq.trans h0)

theorem exact_weighted_tail (H : ℝ) (hH1 : 1/2 < H) (hH2 : H < 1) :
    (∑' n, binomTail H n * fastRate H n) = H/2 + H*(1-H) := by
  have hrow : (fun n ↦ binomTail H n * fastRate H n) =
      fun n ↦ massA H n - H * binomTail H n := by
    funext n
    unfold massA fastRate
    ring
  rw [hrow, (summable_massA H hH1 hH2).tsum_sub ((summable_binomTail H hH1 hH2).mul_left H),
    tsum_massA H hH1 hH2, tsum_mul_left, tsum_binomTail H hH1 hH2]
  ring


/-- Named normalization range for the exact original lift. -/
structure PositiveHurst where
  h : ℝ
  hhalf : (1/2 : ℝ) < h
  hone : h < 1

lemma PositiveHurst.hpos (H : PositiveHurst) : 0 < H.h := by linarith [H.hhalf]

lemma paper_rate_slow_pos (H : PositiveHurst) (i : Bool) : 0 < slowRate H.h i := by
  cases i
  · simpa [slowRate] using sub_pos.mpr H.hone
  · simpa [slowRate] using H.hpos

lemma paper_rate_gap (H : PositiveHurst) (i : Bool) (n : ℕ) :
    slowRate H.h i < fastRate H.h n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  cases i <;> simp only [slowRate, fastRate, Bool.false_eq_true, if_false, if_true]
  all_goals linarith [H.hone]

lemma paper_rate_fast_pos (H : PositiveHurst) (n : ℕ) : 0 < fastRate H.h n :=
  (paper_rate_slow_pos H true).trans (paper_rate_gap H true n)

lemma paper_slowMass_pos (H : PositiveHurst) (i : Bool) : 0 < slowMass H.h i := by
  have hH := H.hpos
  have ha : 0 < 1-H.h := sub_pos.mpr H.hone
  cases i <;> simp only [slowMass, Bool.false_eq_true, if_false, if_true] <;> positivity

lemma paper_coupling_sq (H : PositiveHurst) (i : Bool) (n : ℕ) :
    coupling H.h i n ^ 2 =
      slowMass H.h i * binomTail H.h n * (fastRate H.h n ^ 2 - slowRate H.h i ^ 2) := by
  unfold coupling
  refine Real.sq_sqrt (mul_nonneg (mul_nonneg (paper_slowMass_pos H i).le
    (binomTail_pos_of_hurst H.h H.hhalf H.hone n).le) (sub_nonneg.mpr ?_))
  exact pow_le_pow_left₀ (paper_rate_slow_pos H i).le (paper_rate_gap H i n).le 2

lemma paper_summable_lambda (H : PositiveHurst) :
    Summable (fun n ↦ binomTail H.h n * fastRate H.h n) := by
  have hrow : (fun n ↦ binomTail H.h n * fastRate H.h n) =
      fun n ↦ massA H.h n - H.h * binomTail H.h n := by
    funext n
    unfold massA fastRate
    ring
  rw [hrow]
  exact (summable_massA H.h H.hhalf H.hone).sub
    ((summable_binomTail H.h H.hhalf H.hone).mul_left H.h)

lemma paper_sigmaTerm_simp (H : PositiveHurst) (i : Bool) (n : ℕ) :
    sigmaTerm H.h i n =
      (slowMass H.h i / slowRate H.h i) *
        (binomTail H.h n * fastRate H.h n) *
        ((fastRate H.h n - slowRate H.h i)/(fastRate H.h n + slowRate H.h i)) := by
  unfold sigmaTerm
  rw [paper_coupling_sq]
  have hs := paper_rate_slow_pos H i
  have hf := paper_rate_fast_pos H n
  field_simp [hs.ne', (add_pos hf hs).ne', (add_pos hs hf).ne']
  ring

lemma paper_sigmaTerm_pos (H : PositiveHurst) (i : Bool) (n : ℕ) :
    0 < sigmaTerm H.h i n := by
  rw [paper_sigmaTerm_simp]
  have h1 := paper_slowMass_pos H i
  have h2 := paper_rate_slow_pos H i
  have h3 := paper_rate_fast_pos H n
  have h4 := binomTail_pos_of_hurst H.h H.hhalf H.hone n
  have h5 := sub_pos.mpr (paper_rate_gap H i n)
  positivity

lemma paper_summable_sigmaTerm (H : PositiveHurst) (i : Bool) :
    Summable (sigmaTerm H.h i) := by
  have hmajor : Summable (fun n ↦ (slowMass H.h i / slowRate H.h i) *
      (binomTail H.h n * fastRate H.h n)) := (paper_summable_lambda H).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ (paper_sigmaTerm_pos H i n).le)
    (fun n ↦ ?_) hmajor
  rw [paper_sigmaTerm_simp]
  have hr := paper_rate_slow_pos H i
  have hf := paper_rate_fast_pos H n
  have hD := binomTail_pos_of_hurst H.h H.hhalf H.hone n
  have hM := paper_slowMass_pos H i
  apply mul_le_of_le_one_right (by positivity)
  exact (div_le_one (add_pos hf hr)).2 (by linarith)

lemma paper_sigma_pos (H : PositiveHurst) (i : Bool) : 0 < sigma H.h i := by
  unfold sigma
  rw [Real.sqrt_pos]
  exact (paper_sigmaTerm_pos H i 0).trans_le
    ((paper_summable_sigmaTerm H i).le_tsum 0 (fun n _ ↦ (paper_sigmaTerm_pos H i n).le))

#print axioms exact_weighted_tail
#print axioms paper_sigma_pos

end PositiveHurstFBM
