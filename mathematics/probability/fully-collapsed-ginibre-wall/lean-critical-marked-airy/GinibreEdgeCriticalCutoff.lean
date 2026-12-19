import GinibreEdgeMarks
import Mathlib.Analysis.Calculus.MeanValue

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

/-- The eigenvalues of the normalized oscillator after subtracting the turning-point
energy 2 and multiplying by (N^{2/3}). -/
def edgeShiftedEigen (n j : ℕ) : ℝ := edgeDen n * (bulkOscEigen (bulkN n) j - 2)
def edgeEigenStep (n : ℕ) : ℝ := 2 * edgeDen n / bulkN n

lemma edgeEigenStep_pos (n : ℕ) : 0 < edgeEigenStep n :=
  div_pos (mul_pos (by norm_num) (edgeDen_pos n)) (bulkN_pos n)

lemma edgeShiftedEigen_succ (n j : ℕ) :
    edgeShiftedEigen n (j+1) = edgeShiftedEigen n j + edgeEigenStep n := by
  unfold edgeShiftedEigen edgeEigenStep bulkOscEigen
  push_cast
  ring

lemma edgeShiftedEigen_negative (n j : ℕ) : edgeShiftedEigen n j < 0 ↔ j < n+1 := by
  unfold edgeShiftedEigen
  rw [← mul_zero (edgeDen n),mul_lt_mul_iff_right₀ (edgeDen_pos n),sub_neg,bulkOscEigen,div_lt_iff₀ (bulkN_pos n)]
  unfold bulkN
  constructor
  · intro h
    by_contra h'
    have hd : (n:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (Nat.le_of_not_gt h')
    linarith
  · intro h
    have hf : (j:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ h)
    linarith

lemma edgeDen_cube (n : ℕ) : (edgeDen n)^3 = (bulkN n)^2 := by
  unfold edgeDen
  rw [← Real.rpow_mul_natCast (bulkN_pos n).le]
  norm_num

lemma edgeEigenStep_squared_factor (n : ℕ) :
    edgeDen n * (edgeEigenStep n)^2 = 4 := by
  unfold edgeEigenStep
  have hN := bulkN_pos n
  field_simp [hN.ne']
  linear_combination 4 * edgeDen_cube n

/-- Smooth finite-band spectral multiplier on the exact scaled oscillator modes. -/
def edgeCriticalCutSchwartz (n : ℕ) (F : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∑ j ∈ Finset.range (n+1),
    (((F (edgeShiftedEigen n j) : ℝ):ℂ) * (edgePhysicalBasis n).repr (bulkSchwartzLp φ) j) •
      bulkPhysicalSchwartz (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) j

def edgeCriticalCut (n : ℕ) (F : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ)) : BulkL2 :=
  bulkSchwartzLp (edgeCriticalCutSchwartz n F φ)

theorem edgeCriticalCut_coeff (n : ℕ) (F : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ))
    (hF : ∀ t ≥ 0, F t = 0) (j : ℕ) :
    (edgePhysicalBasis n).repr (edgeCriticalCut n F φ) j =
      ((F (edgeShiftedEigen n j) : ℝ):ℂ) * (edgePhysicalBasis n).repr (bulkSchwartzLp φ) j := by
  unfold edgeCriticalCut edgeCriticalCutSchwartz
  simp only [map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul, ← HilbertBasis.repr_apply_apply]
  have hb (i : ℕ) :
      bulkSchwartzLp (bulkPhysicalSchwartz (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) i) =
        edgePhysicalBasis n i := by rw [edgePhysicalBasis_eq_old,bulkPhysicalBasis_toLp]
  simp_rw [hb, HilbertBasis.repr_apply_apply,edgeBasis_inner]
  by_cases h : j<n+1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr h))
  · have hEval : 0 ≤ edgeShiftedEigen n j := le_of_not_gt
      (fun hh => h ((edgeShiftedEigen_negative n j).1 hh))
    rw [hF _ hEval,Complex.ofReal_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun he => h (he ▸ Finset.mem_range.mp hi)
    simp [hne]

theorem edgeCriticalCut_in_band (n : ℕ) (F : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ))
    (hF : ∀ t ≥ 0, F t = 0) : edgeProjector n (edgeCriticalCut n F φ) = edgeCriticalCut n F φ := by
  let B := edgePhysicalBasis n
  apply B.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,edgeProjection_coeff]
  by_cases h : j<n+1
  · rw [if_pos h]
  · rw [if_neg h,← HilbertBasis.repr_apply_apply, edgeCriticalCut_coeff n F φ hF]
    have hEval : 0 ≤ edgeShiftedEigen n j := le_of_not_gt
      (fun hh => h ((edgeShiftedEigen_negative n j).1 hh))
    simp [hF _ hEval]

#print axioms edgeCriticalCut_coeff
#print axioms edgeCriticalCut_in_band
end
end GinibreWall
