import Mathlib.Analysis.Real.Pi.Bounds
import EndoHeatConvex
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Set Filter
open scoped Topology
noncomputable section
namespace EndoSpray

theorem summable_gauss_int {q : ℝ} (hq : 0 < q) :
    Summable fun j : ℤ => Real.exp (-q*(j:ℝ)^2) := by
  have hh : Summable fun j : ℕ => Real.exp (-q*(j:ℝ)^2) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    intro n
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H : (n:ℝ) ≤ (n:ℝ)^2 := by
      cases n with
      | zero => simp
      | succ n => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr H)]
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using hh, by simpa using hh⟩

def rowHeat (t x : ℝ) : ℝ := ∑' j : ℤ, directHeat (Real.pi^2*t*(j:ℝ)^2) x
def rowDual (t x : ℝ) : ℝ := ∑' j : ℤ, dualHeat ((j:ℝ)^2/t) x

theorem summable_rowHeat (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    Summable fun j : ℤ => directHeat (Real.pi^2*t*(j:ℝ)^2) x := by
  refine (summable_gauss_int (show 0 < Real.pi^2*t/x^2 by have := Real.pi_pos; positivity)).congr ?_
  intro j
  unfold directHeat
  congr 1; ring

theorem summable_rowDual (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    Summable fun j : ℤ => dualHeat ((j:ℝ)^2/t) x := by
  refine ((summable_gauss_int (show 0 < x^2/t by positivity)).mul_left x).congr ?_
  intro j
  unfold dualHeat
  congr 2
  ring

theorem row_poisson (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    rowHeat t x = (Real.sqrt (Real.pi*t))⁻¹ * rowDual t x := by
  let A := Real.pi*t/x^2
  have ha : 0 < A := by dsimp [A]; have := Real.pi_pos; positivity
  have H := Real.tsum_exp_neg_mul_int_sq ha
  have hh (j : ℤ) : Real.exp (-Real.pi * A * (j:ℝ)^2) =
      directHeat (Real.pi^2*t*(j:ℝ)^2) x := by
    unfold directHeat A; congr 1; ring
  have hh' (j : ℤ) : Real.exp (-Real.pi / A * (j:ℝ)^2) =
      Real.exp (-((j:ℝ)^2/t)*x^2) := by
    unfold A; congr 1; field_simp [Real.pi_ne_zero,hx.ne',ht.ne']
  simp_rw [hh,hh'] at H
  rw [rowHeat,H,rowDual]
  simp only [dualHeat,tsum_mul_left,← Real.sqrt_eq_rpow]
  have hs : Real.sqrt A = Real.sqrt (Real.pi*t)/x := by
    rw [show A=Real.pi*t/x^2 from rfl,Real.sqrt_div (by have := Real.pi_pos; positivity),Real.sqrt_sq hx.le]
  rw [hs]
  field_simp [hx.ne', (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne']

theorem center_direct (t : ℝ) (ht : 0 < t)
    (h : ∀ x : ℝ, x ∈ Icc (1:ℝ) (3/2) → 3*x^2 < 2*(Real.pi^2*t)) :
    2 * rowHeat t (5/4) < rowHeat t 1 + rowHeat t (3/2) := by
  have wh (j : ℤ) (hj : j ≠ 0) : 1 ≤ (j:ℝ)^2 := by
    have J : 1 ≤ j^2 := by
      rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with J|J
      · simpa using (one_le_pow₀ (show 1 ≤ -j by omega) (n:=2))
      · exact one_le_pow₀ J
    exact_mod_cast J
  have term (j : ℤ) (hj : j ≠ 0) :
      2*directHeat (Real.pi^2*t*(j:ℝ)^2) (5/4) <
      directHeat (Real.pi^2*t*(j:ℝ)^2) 1 + directHeat (Real.pi^2*t*(j:ℝ)^2) (3/2) := by
    have H := strictDirect (l:=1) (r:=3/2) (q:=Real.pi^2*t*(j:ℝ)^2) (by norm_num)
      (by have hj' := wh j hj; have := Real.pi_pos; positivity)
      (fun x hx => (h x hx).trans_le (by nlinarith [mul_nonneg (show 0 ≤ Real.pi^2*t by positivity) (sub_nonneg.mpr (wh j hj))]))
    have HH := H.2 (show (1:ℝ) ∈ Icc 1 (3/2) by norm_num)
      (show (3/2:ℝ) ∈ Icc 1 (3/2) by norm_num)
      (by norm_num : (1:ℝ) ≠ 3/2) (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ))
      (by norm_num : (1/2:ℝ)+(1/2)=1)
    simp only [smul_eq_mul] at HH
    norm_num at HH
    linarith
  unfold rowHeat
  rw [← tsum_mul_left,← (summable_rowHeat t 1 ht (by norm_num)).tsum_add (summable_rowHeat t (3/2) ht (by norm_num))]
  apply Summable.tsum_lt_tsum (i:=1)
  · intro j
    by_cases hj : j=0
    · subst j; norm_num [directHeat]
    · exact (term j hj).le
  · exact term 1 (by norm_num)
  · exact (summable_rowHeat t (5/4) ht (by norm_num)).mul_left _
  · exact (summable_rowHeat t 1 ht (by norm_num)).add (summable_rowHeat t (3/2) ht (by norm_num))

theorem center_dual (t : ℝ) (ht : 0 < t)
    (h : ∀ x : ℝ, x ∈ Icc (1:ℝ) (3/2) → 3 < 2*(1/t)*x^2) :
    2 * rowDual t (5/4) < rowDual t 1 + rowDual t (3/2) := by
  have wh (j : ℤ) (hj : j ≠ 0) : 1 ≤ (j:ℝ)^2 := by
    have J : 1 ≤ j^2 := by
      rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with J|J
      · simpa using (one_le_pow₀ (show 1 ≤ -j by omega) (n:=2))
      · exact one_le_pow₀ J
    exact_mod_cast J
  have term (j : ℤ) (hj : j ≠ 0) :
      2*dualHeat ((j:ℝ)^2/t) (5/4) <
      dualHeat ((j:ℝ)^2/t) 1 + dualHeat ((j:ℝ)^2/t) (3/2) := by
    have H := strictDual (l:=1) (r:=3/2) (q:=(j:ℝ)^2/t) (by norm_num)
      (by have hj' := wh j hj; positivity)
      (fun x hx => (h x hx).trans_le (by
        have H := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (wh j hj) ht.le) (sq_nonneg x)
        linarith))
    have HH := H.2 (show (1:ℝ) ∈ Icc 1 (3/2) by norm_num)
      (show (3/2:ℝ) ∈ Icc 1 (3/2) by norm_num)
      (by norm_num : (1:ℝ) ≠ 3/2) (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ))
      (by norm_num : (1/2:ℝ)+(1/2)=1)
    simp only [smul_eq_mul] at HH
    norm_num at HH
    linarith
  unfold rowDual
  rw [← tsum_mul_left,← (summable_rowDual t 1 ht (by norm_num)).tsum_add (summable_rowDual t (3/2) ht (by norm_num))]
  apply Summable.tsum_lt_tsum (i:=1)
  · intro j
    by_cases hj : j=0
    · subst j; norm_num [dualHeat]
    · exact (term j hj).le
  · exact term 1 (by norm_num)
  · exact (summable_rowDual t (5/4) ht (by norm_num)).mul_left _
  · exact (summable_rowDual t 1 ht (by norm_num)).add (summable_rowDual t (3/2) ht (by norm_num))

theorem center_heat (t : ℝ) (ht : 0 < t) :
    2 * rowHeat t (5/4) < rowHeat t 1 + rowHeat t (3/2) := by
  by_cases h : t ≤ 1/2
  · have hd := center_dual t ht (fun x hx => by
      have H : (2:ℝ) ≤ 1/t := (le_div_iff₀ ht).2 (by linarith)
      have H' : (1:ℝ) ≤ x^2 := by nlinarith [hx.1]
      nlinarith [mul_le_mul H H' (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ 1/t)])
    rw [row_poisson t _ ht (by norm_num), row_poisson t _ ht (by norm_num),
      row_poisson t _ ht (by norm_num)]
    have hP : 0 < (Real.sqrt (Real.pi*t))⁻¹ := inv_pos.mpr
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht))
    nlinarith [mul_lt_mul_of_pos_left hd hP]
  · apply center_direct t ht
    intro x hx
    have H : x^2 ≤ (3/2:ℝ)^2 := by nlinarith [hx.1,hx.2]
    have H' : (9:ℝ) < Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have H'' : (1/2:ℝ) < t := lt_of_not_ge h
    nlinarith [mul_lt_mul H' H''.le (by norm_num : (0:ℝ) < 1/2) (by positivity : 0 ≤ Real.pi^2)]

#print axioms center_heat
