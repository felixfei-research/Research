import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/- Actual collinear cycle geometry and the uniform reference-calibration
trace. Fin(m+2) includes the separate doubled-edge coefficient at n=2.
The third coordinate is the line axis, as in the manuscript's diagonal basis. -/
noncomputable section
namespace NuclearContactDispersion
open Set
open scoped BigOperators

abbrev Coordinate := EuclideanSpace ℝ (Fin 3)
abbrev ResponseTensor := Coordinate →L[ℝ] Coordinate

def cycleNext {m : ℕ} (i : Fin (m+2)) : Fin (m+2) :=
  ⟨(i.val+1)%(m+2),Nat.mod_lt _ (by omega)⟩

private theorem cycleNext_ne {m : ℕ} (i : Fin (m+2)) : cycleNext i ≠ i := by
  intro h
  have hi := i.isLt
  have hV := congrArg Fin.val h
  change (i.val+1)%(m+2) = i.val at hV
  by_cases hh : i.val+1 < m+2
  · rw [Nat.mod_eq_of_lt hh] at hV
    omega
  · have hh' : i.val+1 = m+2 := by omega
    rw [hh',Nat.mod_self] at hV
    omega

def actualLineDistance {m : ℕ} (t : Fin (m+2) → ℝ) (i j : Fin (m+2)) : ℝ :=
  |t i-t j|

theorem actual_line_distance_eq_collinear_norm {m : ℕ} (t : Fin (m+2) → ℝ)
    (e : Coordinate) (he : ‖e‖=1) (i j : Fin (m+2)) :
    ‖t i • e-t j • e‖ = actualLineDistance t i j := by
  rw [← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
  rfl

private theorem actual_line_distance_positive {m : ℕ} (t : Fin (m+2) → ℝ)
    (ht : Function.Injective t) {i j : Fin (m+2)} (hij : i ≠ j) :
    0 < actualLineDistance t i j :=
  abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (ht h)))

/-- Fix vertex 0 and retain the orientation with smaller first neighbor.
At least three vertices are required in the sum using this convention. -/
def canonicalCycles (m : ℕ) : Finset (Equiv.Perm (Fin (m+2))) :=
  Finset.univ.filter (fun p => p 0=0 ∧ p 1<p (Fin.last (m+1)))

def geometricCycleWeight {m : ℕ} (t : Fin (m+2) → ℝ) (p : Equiv.Perm (Fin (m+2))) : ℝ :=
  ∏ i : Fin (m+2), ((actualLineDistance t (p i) (p (cycleNext i)))⁻¹)^3

def collinearCycleCoefficient (m : ℕ) (t : Fin (m+2) → ℝ) : ℝ :=
  if m=0 then (1/2:ℝ)*((actualLineDistance t 0 1)⁻¹)^6
  else ∑ p ∈ canonicalCycles m, geometricCycleWeight t p

theorem collinear_cycle_coefficient_pos (m : ℕ) (t : Fin (m+2) → ℝ)
    (ht : Function.Injective t) : 0 < collinearCycleCoefficient m t := by
  classical
  by_cases h : m=0
  · subst m
    unfold collinearCycleCoefficient
    rw [if_pos rfl]
    exact mul_pos (by norm_num) (pow_pos (inv_pos.mpr
      (actual_line_distance_positive t ht (by decide : (0:Fin 2) ≠ 1))) _)
  · have hW (p : Equiv.Perm (Fin (m+2))) : 0 < geometricCycleWeight t p := by
      unfold geometricCycleWeight
      exact Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (actual_line_distance_positive t ht
        (fun he => cycleNext_ne i (p.injective he).symm))) _)
    let p₀ := Equiv.refl (Fin (m+2))
    have hp : p₀ ∈ canonicalCycles m := by
      simp only [canonicalCycles,Finset.mem_filter,Finset.mem_univ,true_and,p₀,Equiv.refl_apply,
        true_and]
      change 1 % (m+2) < m+1
      rw [Nat.mod_eq_of_lt (by omega : 1 < m+2)]
      omega
    rw [collinearCycleCoefficient,if_neg h]
    exact (hW p₀).trans_le (Finset.single_le_sum (fun p _ => (hW p).le) hp)

def collinearAxisFactor (i : Fin 3) : ℝ := if i=2 then -2 else 1

def actualDipoleT : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal collinearAxisFactor

theorem actual_dipole_axis_tensor :
    actualDipoleT = (1 : Matrix (Fin 3) (Fin 3) ℝ)-
      ((3:ℝ) • (Matrix.of (fun (i j : Fin 3) => (if i=2 then (1:ℝ) else 0)*(if j=2 then (1:ℝ) else 0))) : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualDipoleT,collinearAxisFactor,Matrix.diagonal_apply,Matrix.one_apply,Matrix.of_apply,Fin.ext_iff]

def actualTensorEntries (B : ResponseTensor) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => B (EuclideanSpace.single j (1:ℝ)) i

def actualCollinearTrace (n : ℕ) (B : ResponseTensor) : ℝ :=
  Matrix.trace (actualDipoleT^n*actualTensorEntries B)

def actualReferenceTrace (n : ℕ) : ℝ := 2+(-2:ℝ)^n

private theorem actual_dipole_diagonal_pow (n : ℕ) :
    actualDipoleT^n = Matrix.diagonal (fun i => collinearAxisFactor i ^ n) := by
  induction n with
  | zero => simp only [pow_zero,Matrix.diagonal_one]
  | succ n ih =>
    rw [pow_succ,ih,actualDipoleT,Matrix.diagonal_mul_diagonal]
    simp only [pow_succ]

theorem actual_collinear_trace_coordinates (n : ℕ) (B : ResponseTensor) :
    actualCollinearTrace n B =
      actualTensorEntries B 0 0+actualTensorEntries B 1 1+(-2:ℝ)^n*actualTensorEntries B 2 2 := by
  simp only [actualCollinearTrace,actual_dipole_diagonal_pow,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,
    Fin.sum_univ_three,collinearAxisFactor]
  norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] <;> ring

private theorem actual_tensor_diag_norm_le (B : ResponseTensor) (i : Fin 3) :
    |actualTensorEntries B i i| ≤ ‖B‖ := by
  let e : Coordinate := EuclideanSpace.single i (1:ℝ)
  have hE : ‖e‖ = 1 := by simp only [e,EuclideanSpace.norm_single,norm_one]
  calc
    _ ≤ ‖B e‖ := by simpa only [actualTensorEntries,e,Real.norm_eq_abs] using PiLp.norm_apply_le (B e) i
    _ ≤ ‖B‖*‖e‖ := B.le_opNorm e
    _ = _ := by rw [hE,mul_one]

theorem actual_collinear_uncalibrated_trace_bound (n : ℕ) (B : ResponseTensor) :
    |actualCollinearTrace n B| ≤ (2+(2:ℝ)^n)*‖B‖ := by
  rw [actual_collinear_trace_coordinates]
  have ha := abs_add_le (actualTensorEntries B 0 0+actualTensorEntries B 1 1)
    ((-2:ℝ)^n*actualTensorEntries B 2 2)
  rw [abs_mul,abs_pow,show |(-2:ℝ)|=2 by norm_num] at ha
  have hb := abs_add_le (actualTensorEntries B 0 0) (actualTensorEntries B 1 1)
  have hc := mul_le_mul_of_nonneg_left (actual_tensor_diag_norm_le B 2)
    (pow_nonneg (by norm_num : (0:ℝ)≤2) n)
  nlinarith only [ha,hb,hc,actual_tensor_diag_norm_le B 0,actual_tensor_diag_norm_le B 1]

theorem actual_reference_trace_calibration {n : ℕ} (hn : 2 ≤ n) :
    0 < |actualReferenceTrace n| ∧
      2+(2:ℝ)^n ≤ (5/3:ℝ)*|actualReferenceTrace n| := by
  rcases Nat.even_or_odd n with he | ho
  · have hx : 0 ≤ (2:ℝ)^n := pow_nonneg (by norm_num) _
    have hA : 0 < (2:ℝ)+2^n := by linarith
    unfold actualReferenceTrace
    rw [he.neg_pow,abs_of_pos hA]
    exact ⟨hA,by linarith⟩
  · have hn' : 3 ≤ n := by
      obtain ⟨k,hk⟩ := ho
      omega
    have h8 : (8:ℝ) ≤ 2^n := by
      simpa only [show (2:ℝ)^3=8 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn'
    have hN : (2:ℝ)-2^n < 0 := by linarith
    unfold actualReferenceTrace
    rw [ho.neg_pow,← sub_eq_add_neg,abs_of_neg hN]
    exact ⟨by linarith,by linarith⟩

theorem actual_collinear_calibrated_trace_bound {n : ℕ} (hn : 2 ≤ n) (B : ResponseTensor) :
    |actualCollinearTrace n B| ≤ ((5/3:ℝ)*|actualReferenceTrace n|)*‖B‖ :=
  (actual_collinear_uncalibrated_trace_bound n B).trans
    (mul_le_mul_of_nonneg_right (actual_reference_trace_calibration hn).2 (norm_nonneg B))

theorem actual_calibration_scalar_ratio_at_three :
    (2+(2:ℝ)^3)/|actualReferenceTrace 3| = (5/3:ℝ) := by
  norm_num [actualReferenceTrace]

theorem actual_collinear_trace_sub (n : ℕ) (A B : ResponseTensor) :
    actualCollinearTrace n (A-B) = actualCollinearTrace n A-actualCollinearTrace n B := by
  simp only [actual_collinear_trace_coordinates,actualTensorEntries,ContinuousLinearMap.sub_apply,
    PiLp.sub_apply]
  ring

end NuclearContactDispersion

#print axioms NuclearContactDispersion.collinear_cycle_coefficient_pos
#print axioms NuclearContactDispersion.actual_collinear_calibrated_trace_bound
