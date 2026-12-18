import GinibreBulkKernelStrong
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix
open scoped ComplexConjugate InnerProductSpace

namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

section Gram
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

structure PositivePairing (H : Type*) [AddCommGroup H] [Module ℂ H] where
  pair : H → H → ℂ
  add_right : ∀ x y z, pair x (y+z) = pair x y + pair x z
  smul_right : ∀ (c : ℂ) x y, pair x (c • y) = c * pair x y
  hermitian : ∀ x y, star (pair x y) = pair y x
  positive : ∀ x ≠ 0, 0 < (pair x x).re

def PositivePairing.gram (P : PositivePairing H) {I : Type*} (f : I → H) : Matrix I I ℂ :=
  fun i j => P.pair (f i) (f j)

lemma PositivePairing.zero_right (P : PositivePairing H) (x : H) : P.pair x 0 = 0 := by
  simpa using P.smul_right 0 x 0

lemma PositivePairing.zero_left (P : PositivePairing H) (x : H) : P.pair 0 x = 0 := by
  rw [← P.hermitian x 0, P.zero_right, star_zero]

lemma PositivePairing.sub_right (P : PositivePairing H) (x y z : H) :
    P.pair x (y-z) = P.pair x y - P.pair x z := by
  rw [sub_eq_add_neg,P.add_right, ← neg_one_smul ℂ z,P.smul_right,neg_one_mul, ← sub_eq_add_neg]

lemma PositivePairing.sub_left (P : PositivePairing H) (x y z : H) :
    P.pair (x-y) z = P.pair x z - P.pair y z := by
  rw [← P.hermitian z (x-y),P.sub_right,star_sub,P.hermitian,P.hermitian]

lemma PositivePairing.smul_left (P : PositivePairing H) (c : ℂ) (x y : H) :
    P.pair (c • x) y = star c * P.pair x y := by
  rw [← P.hermitian y (c • x),P.smul_right,StarMul.star_mul,P.hermitian,mul_comm]

lemma PositivePairing.diagonal_real (P : PositivePairing H) (x : H) :
    P.pair x x = ((P.pair x x).re:ℂ) := by
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im (P.hermitian x x)
    change (starRingEnd ℂ (P.pair x x)).im = _ at h
    simp only [Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith

lemma PositivePairing.diagonal_nonneg (P : PositivePairing H) (x : H) : 0 ≤ (P.pair x x).re := by
  by_cases h : x=0
  · simp [h,P.zero_right]
  · exact (P.positive x h).le

theorem bulkGramHadamard (P : PositivePairing H) (m : ℕ) (f : Fin m → H) :
    ‖(P.gram f).det‖ ≤ ∏ i, (P.pair (f i) (f i)).re := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hv : f 0 = 0
    · rw [Matrix.det_eq_zero_of_row_eq_zero 0 (fun i => by simp [PositivePairing.gram,hv,P.zero_left]),norm_zero]
      exact Finset.prod_nonneg (fun i _ => P.diagonal_nonneg (f i))
    let q : ℂ := P.pair (f 0) (f 0)
    have hq : 0 < q.re := P.positive _ hv
    have hqr : q = (q.re:ℂ) := P.diagonal_real (f 0)
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq
    let A : Matrix Unit Unit ℂ := fun _ _ => q
    let Ainv : Matrix Unit Unit ℂ := fun _ _ => q⁻¹
    let U : Matrix Unit (Fin m) ℂ := fun _ j => P.pair (f 0) (f j.succ)
    let L : Matrix (Fin m) Unit ℂ := fun i _ => P.pair (f i.succ) (f 0)
    let D : Matrix (Fin m) (Fin m) ℂ := fun i j => P.pair (f i.succ) (f j.succ)
    let c : Fin m → ℂ := fun j => q⁻¹ * U () j
    let g : Fin m → H := fun j => f j.succ - c j • f 0
    have hA₁ : Ainv*A = 1 := by
      ext i j
      cases i; cases j
      simp [Matrix.mul_apply,Ainv,A,hq0,Matrix.one_apply]
    have hA₂ : A*Ainv = 1 := by
      ext i j
      cases i; cases j
      simp [Matrix.mul_apply,Ainv,A,hq0,Matrix.one_apply]
    letI : Invertible A := ⟨Ainv,hA₁,hA₂⟩
    have hS : P.gram g = D-L*Ainv*U := by
      ext i j
      change P.pair (f i.succ-c i • f 0) (f j.succ-c j • f 0) = _
      have ho (j : Fin m) : P.pair (f 0) (f j.succ-c j • f 0) = 0 := by
        rw [P.sub_right,P.smul_right]
        unfold c U
        rw [mul_comm (q⁻¹ * _) q,← mul_assoc q q⁻¹,mul_inv_cancel₀ hq0,one_mul,sub_self]
      rw [P.sub_left,P.smul_left,ho,mul_zero,sub_zero,P.sub_right,P.smul_right]
      simp only [Matrix.sub_apply,Matrix.mul_apply,Finset.univ_unique,Finset.sum_singleton,
        Ainv,L,D,c,U,Unique.default_eq]
      ring
    let E : Unit ⊕ Fin m ≃ Fin (m+1) :=
      (Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl (Fin m))).trans
        ((finSumFinEquiv (m := 1) (n := m)).trans (finCongr (Nat.add_comm 1 m)))
    have hzr : E (Sum.inl ()) = 0 := rfl
    have hsu (i : Fin m) : E (Sum.inr i) = i.succ := by
      apply Fin.ext
      simp [E,finSumFinEquiv_apply_right,Fin.val_succ]
    have hE : (P.gram f).submatrix E E = Matrix.fromBlocks A U L D := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · cases i; cases j; simp [Matrix.submatrix_apply, hzr,PositivePairing.gram,A,q]
      · cases i; simp [Matrix.submatrix_apply,hzr,hsu,PositivePairing.gram,U]
      · cases j; simp [Matrix.submatrix_apply,hzr,hsu,PositivePairing.gram,L]
      · simp [Matrix.submatrix_apply,hsu,PositivePairing.gram,D]
    have hdet : (P.gram f).det = q * (P.gram g).det := by
      rw [← Matrix.det_submatrix_equiv_self E, hE,Matrix.det_fromBlocks₁₁,Matrix.det_unique, hS]
      rfl
    have hmon (i : Fin m) : (P.pair (g i) (g i)).re ≤ (P.pair (f i.succ) (f i.succ)).re := by
      have hf : f i.succ = g i + c i • f 0 := by unfold g; exact (sub_add_cancel _ _).symm
      have hz : P.pair (f 0) (g i) = 0 := by
        unfold g
        rw [P.sub_right,P.smul_right]
        unfold c U
        rw [mul_comm (q⁻¹ * _) q,← mul_assoc q q⁻¹,mul_inv_cancel₀ hq0,one_mul,sub_self]
      have hz' : P.pair (g i) (f 0) = 0 := by rw [← P.hermitian,hz,star_zero]
      conv_rhs => rw [hf]
      rw [P.add_right,P.smul_right,← P.hermitian (g i) (g i + c i • f 0),P.add_right,
        P.smul_right,hz',mul_zero,add_zero,P.hermitian,
        ← P.hermitian (f 0) (g i + c i • f 0),P.add_right,hz,zero_add,P.smul_right,
        StarMul.star_mul,P.hermitian]
      simp only [Complex.add_re]
      have hpos := P.diagonal_nonneg (c i • f 0)
      rw [P.smul_left,P.smul_right] at hpos
      linarith [show ((c i) * (P.pair (f 0) (f 0) * star (c i))).re =
        (star (c i) * ((c i) * P.pair (f 0) (f 0))).re by congr 1; ring]
    rw [hdet,norm_mul, hqr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.le,Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left ((ih g).trans (Finset.prod_le_prod
      (fun i _ => P.diagonal_nonneg (g i)) (fun i _ => hmon i))) hq.le

end Gram

#print axioms bulkGramHadamard
end
end GinibreWall
