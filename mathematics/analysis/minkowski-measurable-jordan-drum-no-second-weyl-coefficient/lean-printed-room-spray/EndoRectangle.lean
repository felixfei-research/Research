import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set MeasureTheory
noncomputable section
namespace EndoSpray
def width (a v x : ℝ) : ℝ := Real.sqrt (v-(a*x)^2)

theorem width_antitone (a v : ℝ) (ha : 0 ≤ a) :
    AntitoneOn (width a v) (Ici 0) := by
  intro x hx y hy hxy
  apply Real.sqrt_le_sqrt
  have H : 0 ≤ a*x := mul_nonneg ha hx
  have H' := mul_le_mul_of_nonneg_left hxy ha
  nlinarith

def rectCount (a b v : ℝ) : ℕ :=
  ∑ i ∈ Finset.range ⌊Real.sqrt v/a⌋₊, ⌊width a v (i+1)/b⌋₊

theorem width_zero_of_ge {a v x : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hx : Real.sqrt v/a ≤ x) : width a v x = 0 := by
  have hh := (div_le_iff₀ ha).mp hx
  have hh' := Real.sq_sqrt hv
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [Real.sqrt_nonneg v])

theorem rectCount_zero_below {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : v < a^2+b^2) : rectCount a b v = 0 := by
  unfold rectCount
  apply Finset.sum_eq_zero
  intro i hi
  apply Nat.floor_eq_zero.mpr
  apply (div_lt_iff₀ hb).2
  rw [one_mul,width]
  apply (Real.sqrt_lt' hb).2
  have h : a ≤ a*(i+1 : ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  nlinarith

theorem rectCount_area_bounds {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) :
    let L := Real.sqrt v / a
    let area := (∫ x in (0:ℝ)..L, width a v x) / b
    (rectCount a b v : ℝ) ≤ area ∧
      area - (rectCount a b v : ℝ) ≤ Real.sqrt v/b + Real.sqrt v/a := by
  dsimp only
  let L := Real.sqrt v/a
  let n := ⌊L⌋₊
  let f := fun x => width a v x / b
  have hL : 0 ≤ L := div_nonneg (Real.sqrt_nonneg _) ha.le
  have hn : (n:ℝ) ≤ L := Nat.floor_le hL
  have hn' : L < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hf : AntitoneOn f (Ici 0) :=
    fun x hx y hy h => div_le_div_of_nonneg_right (width_antitone a v ha.le hx hy h) hb.le
  have hnon (x : ℝ) : 0 ≤ f x := div_nonneg (Real.sqrt_nonneg _) hb.le
  have hfzero (x : ℝ) (hx : L ≤ x) : f x = 0 := by
    simp [f,width_zero_of_ge ha hv hx]
  have hInt (r s : ℝ) (hr : 0 ≤ r) (hs : r ≤ s) : IntervalIntegrable f volume r s :=
    (hf.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))).intervalIntegrable
  have hn1 : L ≤ (n+1:ℕ) := by exact_mod_cast hn'.le
  have hEq : (∫ x in (0:ℝ)..(n+1:ℕ), f x) = ∫ x in (0:ℝ)..L, f x := by
    have hzero : (∫ x in L..(n+1:ℕ), f x) = 0 := by
      rw [intervalIntegral.integral_congr (g:=fun _ => 0)]
      · simp
      · rw [uIcc_of_le hn1]
        exact fun x hx => hfzero x hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt _ _ le_rfl hL)
      (hInt _ _ hL hn1), hzero, add_zero]
  have hRight : (∑ i ∈ Finset.range n, f (i+1)) ≤ ∫ x in (0:ℝ)..L, f x := by
    have h1 : AntitoneOn f (Icc (0:ℝ) (0+n)) := hf.mono Icc_subset_Ici_self
    have h2 := h1.sum_le_integral
    have h3 := intervalIntegral.integral_nonneg (μ:=volume) hn (fun x _ => hnon x)
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hInt _ _ le_rfl (Nat.cast_nonneg n)) (hInt _ _ (Nat.cast_nonneg n) hn)
    simp only [zero_add,Nat.cast_add,Nat.cast_one] at h2
    linarith
  have hLeft : (∫ x in (0:ℝ)..L, f x) ≤ f 0 + ∑ i ∈ Finset.range n, f (i+1) := by
    have h1 : AntitoneOn f (Icc (0:ℝ) (0+(n+1:ℕ))) := hf.mono Icc_subset_Ici_self
    have H := h1.integral_le_sum
    simp only [zero_add, hEq, Finset.sum_range_succ', Nat.cast_succ, Nat.cast_zero] at H
    push_cast at hEq
    linarith
  have he : (rectCount a b v : ℝ) = ∑ i ∈ Finset.range n, (⌊f (i+1)⌋₊ : ℝ) := by
    simp [rectCount,n,L,f]
  have hfl : (rectCount a b v : ℝ) ≤ ∑ i ∈ Finset.range n, f (i+1) := by
    rw [he]
    exact Finset.sum_le_sum fun i _ => Nat.floor_le (hnon _)
  have hfr : (∑ i ∈ Finset.range n, f (i+1)) ≤ (rectCount a b v : ℝ) + n := by
    have H : (∑ _i ∈ Finset.range n, (1:ℝ)) = n := by simp
    rw [he,← H, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
  change _ ≤ (∫ x in (0:ℝ)..L, width a v x)/b ∧ _
  have heq : (∫ x in (0:ℝ)..L, width a v x)/b = ∫ x in (0:ℝ)..L, f x := by
    rw [← intervalIntegral.integral_div]
  have hf0 : f 0 = Real.sqrt v/b := by simp [f,width]
  rw [heq]
  exact ⟨hfl.trans hRight,by linarith only [hLeft,hfr,hn,hf0]⟩
#print axioms rectCount_area_bounds
