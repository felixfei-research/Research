import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open Set Finset
open scoped BigOperators
namespace IRWHarmonic

noncomputable def occupationWeight (R : ℝ) (j : ℕ) : ℝ :=
  ((j:ℝ)+1)^(-(1:ℝ)/4) * min 1 (R^4/((j:ℝ)+1)^2)

theorem occupationWeight_positive (R : ℝ) (j : ℕ) :
    0≤occupationWeight R j := by unfold occupationWeight; positivity

theorem power_sum_early (N : ℕ) :
    ∑ j∈Finset.range N, ((j:ℝ)+1)^(-(1:ℝ)/4) ≤ 1 + ((N:ℝ)^(3/4:ℝ))/(3/4) := by
  cases N with
  | zero => norm_num
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_add,Real.one_rpow]
    have hmono : AntitoneOn (fun x : ℝ=>x^(-(1:ℝ)/4)) (Set.Icc ((1:ℕ):ℝ) ((N+1:ℕ):ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (by have H := hx.1; norm_num at H; linarith) hxy (by norm_num)
    have HH := hmono.sum_le_integral_Ico (show 1≤N+1 by omega)
    have hs : (∑ i∈Finset.Ico 1 (N+1), ((i+1:ℕ):ℝ)^(-(1:ℝ)/4)) =
        ∑ j∈Finset.range N, ((j:ℝ)+1+1)^(-(1:ℝ)/4) := by
      rw [←show Finset.Ico 0 N = Finset.range N by simp,←Finset.sum_Ico_add _ 0 N 1]
      push_cast
      simp [add_comm,add_left_comm,add_assoc]
    rw [hs] at HH
    have hf := integral_rpow (a:=1) (b:=((N+1:ℕ):ℝ)) (r:=-(1:ℝ)/4) (Or.inl (by norm_num))
    change ∑ j∈Finset.range N, (((j+1:ℕ):ℝ)+1)^(-(1:ℝ)/4)+1 ≤
      1+((N+1:ℕ):ℝ)^(3/4:ℝ)/(3/4)
    push_cast
    simp only [Nat.cast_one] at HH
    rw [hf] at HH
    norm_num at HH
    linarith

theorem power_sum_late (K N : ℕ) (hK : 0<K) (hKN : K≤N) :
    ∑ j∈Finset.Ico K N, ((j:ℝ)+1)^(-(9:ℝ)/4) ≤ (4/5:ℝ)*(K:ℝ)^(-(5:ℝ)/4) := by
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  have hKN' : (K:ℝ)≤N := by exact_mod_cast hKN
  have hmono : AntitoneOn (fun x : ℝ=>x^(-(9:ℝ)/4)) (Set.Icc (K:ℝ) (N:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hK'.trans_le hx.1) hxy (by norm_num)
  have HH := hmono.sum_le_integral_Ico hKN
  push_cast at HH
  refine HH.trans ?_
  rw [integral_rpow (Or.inr ⟨by norm_num,by rw [uIcc_of_le hKN']; exact fun h=>not_le_of_gt hK' h.1⟩)]
  norm_num
  have hn : 0≤(N:ℝ)^(-(5:ℝ)/4) := by positivity
  linarith

theorem occupationWeight_lt_early (R : ℝ) (j : ℕ) :
    occupationWeight R j≤((j:ℝ)+1)^(-(1:ℝ)/4) := by
  unfold occupationWeight
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)

theorem occupationWeight_lt_late (R : ℝ) (j : ℕ) :
    occupationWeight R j≤R^4*((j:ℝ)+1)^(-(9:ℝ)/4) := by
  unfold occupationWeight
  let t : ℝ := (j:ℝ)+1
  have ht : 0<t := by unfold t; positivity
  change t^(-(1:ℝ)/4)*min 1 (R^4/t^2) ≤ R^4*t^(-(9:ℝ)/4)
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
  rw [show -(9:ℝ)/4= -(1:ℝ)/4 + (-2:ℝ) by norm_num,Real.rpow_add ht,
    Real.rpow_neg ht.le]
  rw [div_eq_mul_inv (R^4) (t^2)]
  rw [Real.rpow_two]
  ac_rfl

theorem power_radius_combine {R : ℝ} (hR : 1≤R) (i : ℕ) (hi : (i:ℝ)≤2*R^2) :
    (i:ℝ)^(3/4:ℝ)≤2*R^(3/2:ℝ) := by
  have hR0 : 0≤R := by linarith
  have hp := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(i:ℝ)) hi (by norm_num : 0≤(3/4:ℝ))
  refine hp.trans ?_
  rw [Real.mul_rpow (by norm_num) (sq_nonneg R),←Real.rpow_natCast R 2,←Real.rpow_mul hR0]
  norm_num
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (by norm_num : (3/4:ℝ)≤1))

theorem power_radius_tail {R : ℝ} (hR : 1≤R) (K : ℕ) (hK : R^2≤(K:ℝ)) :
    R^4 * (K:ℝ)^(-(5:ℝ)/4) ≤ R^(3/2:ℝ) := by
  have hR0 : 0<R := by linarith
  have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR0) hK (by norm_num : -(5:ℝ)/4≤0)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0≤R^4)).trans_eq ?_
  rw [←Real.rpow_natCast R 2,←Real.rpow_mul hR0.le]
  rw [←Real.rpow_natCast R 4,←Real.rpow_add hR0]
  norm_num

theorem actual_occupation_time_bound {R : ℝ} (hR : 1≤R) (N : ℕ) :
    ∑ j∈Finset.range N, occupationWeight R j ≤ 5*R^(3/2:ℝ) := by
  let K := ⌈R^2⌉₊
  have hK : R^2≤(K:ℝ) := Nat.le_ceil _
  have hK' : (K:ℝ)≤2*R^2 := by
    have hh := Nat.ceil_lt_add_one (sq_nonneg R)
    change (K:ℝ)<R^2+1 at hh
    nlinarith
  have hK0 : 0<K := by
    have H : 0<(K:ℝ) := (sq_pos_of_pos (by linarith : 0<R)).trans_le hK
    exact_mod_cast H
  have hRp : 1≤R^(3/2:ℝ) := by
    simpa only [Real.one_rpow] using (Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) hR (by norm_num : 0≤(3/2:ℝ)))
  by_cases hKN : K≤N
  · rw [←Finset.sum_range_add_sum_Ico _ hKN]
    have hhead := (Finset.sum_le_sum (fun j (_ : j∈Finset.range K)=>occupationWeight_lt_early R j)).trans (power_sum_early K)
    have htail := Finset.sum_le_sum (fun j (_ : j∈Finset.Ico K N)=>occupationWeight_lt_late R j)
    rw [←Finset.mul_sum] at htail
    have H₁ := power_radius_combine hR K hK'
    have H₂ := htail.trans (mul_le_mul_of_nonneg_left (power_sum_late K N hK0 hKN) (by positivity))
    have H₃ := power_radius_tail hR K hK
    linarith
  · have hN : (N:ℝ)≤2*R^2 := (show (N:ℝ)≤K by exact_mod_cast (show N≤K by omega)).trans hK'
    have H := (Finset.sum_le_sum (fun j (_ : j∈Finset.range N)=>occupationWeight_lt_early R j)).trans (power_sum_early N)
    have H₁ := power_radius_combine hR N hN
    linarith

end IRWHarmonic
