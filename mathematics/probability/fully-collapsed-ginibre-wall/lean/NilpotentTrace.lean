import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace GinibreWall
open Matrix

noncomputable def shift (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if j.val = i.val+1 then (Real.sqrt (2*(j.val:ℝ)/N):ℝ) else 0

noncomputable def pathWeight (N : ℕ) (k : ℕ) : ℕ → ℂ
  | 0 => 1
  | m+1 => (Real.sqrt (2*((k+m+1:ℕ):ℝ)/N):ℝ) * pathWeight N k m

theorem shift_pow_apply (N m : ℕ) (i j : Fin N) :
    (shift N ^ m) i j = if j.val = i.val+m then pathWeight N i.val m else 0 := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Nat.add_zero, pathWeight]
    by_cases h : i=j
    · subst j; simp
    · have he : j.val ≠ i.val := fun h' => h (Fin.ext h'.symm)
      simp [Matrix.one_apply_ne h, he]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hm : i.val+m < N
    · let k : Fin N := ⟨i.val+m,hm⟩
      have hk (l : Fin N) : l.val = i.val+m ↔ l=k :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp_rw [ih, hk, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      change pathWeight N i.val m * shift N k j = _
      by_cases hj : j.val = i.val+(m+1)
      · have hkj : j.val = k.val+1 := by exact hj
        rw [if_pos hj]
        simp only [shift, if_pos hkj, pathWeight]
        rw [hj, Nat.add_assoc, mul_comm]
      · have hkj : j.val ≠ k.val+1 := hj
        simp [shift,hkj,hj]
    · have hn (l : Fin N) : l.val ≠ i.val+m := fun h => hm (h ▸ l.isLt)
      have hj : j.val ≠ i.val+(m+1) := by omega
      simp [ih,hn,hj]

theorem shift_nilpotent (N : ℕ) : shift N ^ N = 0 := by
  ext i j
  have h : j.val ≠ i.val+N := by omega
  simp [shift_pow_apply,h]

theorem falling_sum (N m : ℕ) :
    ∑ j ∈ Finset.range N, j.descFactorial m = m.factorial * N.choose (m+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_succ]
    rw [Nat.mul_add, Nat.add_comm]

theorem path_normSq (N i m : ℕ) :
    Complex.normSq (pathWeight N i m) =
      (2/(N:ℝ))^m * (((i+m).descFactorial m : ℕ):ℝ) := by
  induction m with
  | zero => simp [pathWeight]
  | succ m ih =>
    rw [pathWeight, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (by positivity), ih, pow_succ, ← Nat.add_assoc,
      Nat.succ_descFactorial_succ, Nat.cast_mul]
    ring

noncomputable def poly (N : ℕ) (c : ℕ → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ m ∈ Finset.range N, c m • (shift N)^m

theorem poly_entry {N : ℕ} (c : ℕ → ℂ) (i j : Fin N) :
    poly N c i j = if i.val ≤ j.val then
        c (j.val-i.val) * pathWeight N i.val (j.val-i.val) else 0 := by
  simp only [poly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shift_pow_apply,
    mul_ite, mul_zero]
  by_cases h : i.val ≤ j.val
  · have hm (m : ℕ) : (j.val = i.val + m) ↔ m = j.val - i.val := by omega
    simp_rw [hm]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)), if_pos h]
  · have hm (m : ℕ) : j.val ≠ i.val + m := by omega
    simp [hm,h]

theorem trace_gram_entry (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (A.conjTranspose * A)).re =
      ∑ j, ∑ i, Complex.normSq (A i j) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.coe_reAddGroupHom, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj]
  rfl

theorem finite_trace (N : ℕ) (c : ℕ → ℂ) :
    (Matrix.trace ((poly N c).conjTranspose * poly N c)).re =
      ∑ m ∈ Finset.range N, Complex.normSq (c m) * (2/(N:ℝ))^m *
        ((m.factorial * N.choose (m+1):ℕ):ℝ) := by
  classical
  rw [trace_gram_entry]
  have h (i j : Fin N) : Complex.normSq (poly N c i j) =
      ∑ m ∈ Finset.range N, if j.val = i.val+m then
        Complex.normSq (c m) * (2/(N:ℝ))^m * (j.val.descFactorial m : ℝ) else 0 := by
    rw [poly_entry]
    by_cases h : i.val ≤ j.val
    · have hm (m : ℕ) : j.val = i.val+m ↔ m = j.val-i.val := by omega
      simp_rw [hm]
      rw [if_pos h, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Complex.normSq_mul, path_normSq, show i.val+(j.val-i.val) = j.val by omega, mul_assoc]
    · have hm (m : ℕ) : j.val ≠ i.val+m := by omega
      simp [h, hm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  apply Finset.sum_congr rfl
  intro m _
  have hs (j : Fin N) : (∑ i : Fin N, if j.val = i.val+m then
        Complex.normSq (c m) * (2/(N:ℝ))^m * (j.val.descFactorial m : ℝ) else 0) =
        Complex.normSq (c m) * (2/(N:ℝ))^m * (j.val.descFactorial m : ℝ) := by
    by_cases hj : m ≤ j.val
    · let i₀ : Fin N := ⟨j.val-m, by omega⟩
      have he (i : Fin N) : j.val = i.val+m ↔ i = i₀ := by
        constructor
        · intro hh; apply Fin.ext; change i.val = j.val-m; omega
        · rintro rfl; change j.val = j.val-m+m; omega
      simp_rw [he]
      simp
    · have he (i : Fin N) : j.val ≠ i.val+m := by omega
      simp [he,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j.val < m)]
  rw [Finset.sum_comm]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k.descFactorial m : ℝ))]
  exact_mod_cast falling_sum N m

noncomputable def coeff (u : ℝ) (m : ℕ) : ℂ :=
  (-(u:ℂ) * Complex.I)^m / (m.factorial:ℂ)

theorem coeff_normSq (u : ℝ) (m : ℕ) :
    Complex.normSq (coeff u m) = u^(2*m) / (m.factorial:ℝ)^2 := by
  simp only [coeff, Complex.normSq_div, map_pow, Complex.normSq_mul,
    Complex.normSq_neg, Complex.normSq_I, mul_one, Complex.normSq_ofReal,
    Complex.normSq_natCast]
  rw [pow_mul, sq, sq]

theorem eq5_choose (N : ℕ) (u : ℝ) :
    (Matrix.trace ((poly N (coeff u)).conjTranspose * poly N (coeff u))).re / (N:ℝ) =
      (∑ m ∈ Finset.range N, (u^(2*m) / (m.factorial:ℝ)^2) * (2/(N:ℝ))^m *
        ((m.factorial * N.choose (m+1):ℕ):ℝ)) / (N:ℝ) := by
  rw [finite_trace]
  simp_rw [coeff_normSq]

end GinibreWall
#print axioms GinibreWall.eq5_choose
#print axioms GinibreWall.finite_trace
#print axioms GinibreWall.shift_nilpotent
