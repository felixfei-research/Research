import LyonsTensorDev
noncomputable section
namespace LyonsTransport
open Set Filter Matrix Complex
open scoped BigOperators Kronecker Matrix.Norms.Operator
variable {d k : ℕ}
local notation "W" => List (Fin d)

def conjGenerators (B : Fin d→Mat k) : Fin d→Mat k :=
  fun i => (B i).map (starRingEnd ℂ)

theorem conjGenerators_skew (B : Fin d→Mat k) (h : ∀ i, (B i)ᴴ= -B i) (i : Fin d) :
    (conjGenerators B i)ᴴ= -conjGenerators B i := by
  ext a b
  have H := congrArg (fun M : Mat k => star (M a b)) (h i)
  simpa [conjGenerators,Matrix.conjTranspose_apply,Matrix.neg_apply] using H

theorem word_conj (B : Fin d→Mat k) (w : W) :
    wordMatrix (conjGenerators B) w = (wordMatrix B w).map (starRingEnd ℂ) := by
  induction w with
  | nil =>
    change (1 : Mat k)=_ 
    simp [wordMatrix]
  | cons a w IH =>
    change conjGenerators B a*wordMatrix (conjGenerators B) w =
      ((B a)*wordMatrix B w).map (starRingEnd ℂ)
    rw [IH,Matrix.map_mul]
    rfl

theorem matrixDev_conj_one (B : Fin d→Mat k) (a b : Fin (k+1)) (q : SignatureState d) :
    matrixDev (conjGenerators B) a b q.val 1 = star (matrixDev B a b q.val 1) := by
  have hq := (entireProjective_iff _).mp q.property.1
  rw [wordDev_tsum _ _ _ _ hq,wordDev_tsum _ _ _ _ hq]
  rw [show star (∑' w : W, wordMatrix B w a b*(q.val w:ℂ)*1^w.length) =
      ∑' w : W, star (wordMatrix B w a b*(q.val w:ℂ)*1^w.length) from
    Complex.conjCLE.toContinuousLinearMap.map_tsum (wordDev_summable B a b q.val hq 1)]
  apply tsum_congr
  intro w
  simp [word_conj,Matrix.map_apply,star_mul']

local notation "Ix" => Fin (k+1)
local notation "KP" => Matrix (Ix×Ix) (Ix×Ix) ℂ

def diagVector : (Ix×Ix)→ℂ := fun p => if p.1=p.2 then 1 else 0

theorem diag_mulVec (M : KP) (a c : Ix) :
    (M *ᵥ diagVector) (a,c) = ∑ b : Ix, M (a,c) (b,b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,diagVector,mul_ite,mul_one,mul_zero]
  simp

theorem tensor_annihilates_diag (B : Fin d→Mat k) (hB : ∀ i,(B i)ᴴ = -B i) (x : Fin d) :
    (B x ⊗ₖ (1 : Mat k)+(1 : Mat k) ⊗ₖ conjGenerators B x) *ᵥ diagVector = 0 := by
  funext p
  obtain ⟨a,c⟩ := p
  rw [diag_mulVec]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Finset.sum_add_distrib,
    conjGenerators,Matrix.map_apply,Matrix.one_apply,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul]
  have e := congrArg (fun X : Mat k => X a c) (hB x)
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply] at e
  simp [eq_comm]
  change 0 = B x a c + star (B x c a)
  rw [e,add_neg_cancel]

theorem nonempty_word_annihilates_diag (B : Fin d→Mat k) (hB : ∀ i,(B i)ᴴ = -B i)
    (w : W) (hw : w≠[]) :
    wordProd (fun x => B x ⊗ₖ (1 : Mat k)+(1 : Mat k) ⊗ₖ conjGenerators B x) w
      *ᵥ (diagVector : (Ix×Ix)→ℂ) = 0 := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a w IH =>
    change ((B a ⊗ₖ (1 : Mat k)+(1 : Mat k) ⊗ₖ conjGenerators B a) *
      wordProd (fun x => B x ⊗ₖ (1 : Mat k)+(1 : Mat k) ⊗ₖ conjGenerators B x) w)
      *ᵥ (diagVector : (Ix×Ix)→ℂ) = 0
    rw [← Matrix.mulVec_mulVec]
    by_cases he : w=[]
    · subst w
      simpa [wordProd] using tensor_annihilates_diag B hB a
    · rw [IH he,Matrix.mulVec_zero]

theorem actual_matrixDev_unitary (B : Fin d→Mat k) (hB : ∀ i,(B i)ᴴ = -B i)
    (q : SignatureState d) (a c : Ix) :
    (∑ b : Ix, matrixDev B a b q.val 1 * star (matrixDev B c b q.val 1)) =
      (if a=c then 1 else 0) := by
  have hq := (entireProjective_iff _).mp q.property.1
  let T := tensorGenerators B (conjGenerators B)
  let e := tensorIndex k k
  let Q := fun x => B x ⊗ₖ (1 : Mat k)+(1 : Mat k) ⊗ₖ conjGenerators B x
  simp_rw [← matrixDev_conj_one B c _ q, matrixDev_tensor_product B (conjGenerators B),
    wordDev_tsum _ _ _ _ hq]
  rw [← Summable.tsum_finsetSum]
  · apply (tsum_eq_single ([] : W) _).trans
    · have K (b : Ix) : (tensorIndex k k (a,b) = tensorIndex k k (c,b)) ↔ a=c := by
        simp
      -- The column is the diagonal pair; summing the identity picks that pair once.
      by_cases hac : a=c
      · subst c
        simp [wordMatrix,q.property.2.1,Matrix.one_apply]
      · simp [wordMatrix,q.property.2.1,Matrix.one_apply,hac,
          show ∀ b : Ix, ¬ (a=b ∧ c=b) from fun b h => hac (h.1.trans h.2.symm)]
    · intro w hw
      simp only [one_pow,mul_one]
      simp only [show tensorGenerators B (conjGenerators B) = T from rfl,
        show tensorIndex k k = e from rfl]
      have he (b : Ix) : wordMatrix T w (e (a,c)) (e (b,b)) = wordProd Q w (a,c) (b,b) := by
        unfold T Q e
        rw [word_tensor_reindex]
        simp [Matrix.reindex]
      simp_rw [he,← Finset.sum_mul,← diag_mulVec]
      rw [nonempty_word_annihilates_diag B hB w hw]
      simp
  · intro b hb
    exact wordDev_summable T _ _ _ hq 1

theorem matrixDev_unit_bound (B : Fin d→Mat k) (hB : ∀ i,(B i)ᴴ = -B i)
    (q : SignatureState d) (a b : Ix) : ‖matrixDev B a b q.val 1‖≤1 := by
  have h := actual_matrixDev_unitary B hB q a a
  have hp (b : Ix) :
      (matrixDev B a b q.val 1 * star (matrixDev B a b q.val 1)).re = ‖matrixDev B a b q.val 1‖^2 := by
    let z := matrixDev B a b q.val 1
    change (z * (starRingEnd ℂ) z).re = ‖z‖^2
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have hh := congrArg Complex.re h
  simp only [if_true,Complex.one_re,Complex.re_sum,hp] at hh
  have H := (Finset.single_le_sum (f:=fun j : Ix => ‖matrixDev B a j q.val 1‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans hh.le
  nlinarith [norm_nonneg (matrixDev B a b q.val 1)]

#print axioms actual_matrixDev_unitary
#print axioms matrixDev_unit_bound
end LyonsTransport
