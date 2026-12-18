import LyonsShuffleProductSum
noncomputable section
namespace LyonsTransport
open Set Filter Matrix
open scoped BigOperators Kronecker Matrix.Norms.Operator
variable {d : ℕ}
local notation "W" => List (Fin d)

theorem wordDev_summable {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1))
    (q : W→ℝ) (hq : entireWords q) (z : ℂ) :
    Summable (fun w : W => wordMatrix B w a b*(q w:ℂ)*z^w.length) := by
  let J : ℝ := ↑(Finset.univ.sup fun i : Fin d => ‖B i‖₊)
  have Jb (i : Fin d) : ‖B i‖≤J :=
    Finset.le_sup (f:=fun i => ‖B i‖₊) (Finset.mem_univ i)
  apply Summable.of_norm
  apply (summable_word_majorant q hq (J*‖z‖) (by positivity)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro w
  rw [norm_mul,norm_mul,Complex.norm_real,norm_pow,mul_pow]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((norm_entry_word (wordMatrix B w) a b).trans (norm_wordMatrix B J Jb w)) (norm_nonneg (q w)))
    (pow_nonneg (norm_nonneg z) w.length)
  exact h.trans_eq (by ring)

theorem wordDev_tsum {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1))
    (q : W→ℝ) (hq : entireWords q) (z : ℂ) :
    matrixDev B a b q z = ∑' w : W, wordMatrix B w a b*(q w:ℂ)*z^w.length := by
  let f := fun w : W => wordMatrix B w a b*(q w:ℂ)*z^w.length
  rw [fiber_sum_aggregate (wordDev_summable B a b q hq z) List.length]
  apply tsum_congr
  intro n
  change matrixCoeff B a b q n*z^n = ∑' w : {w : W // w.length=n}, f w.val
  rw [degree_word_fibers f n]
  simp [f,matrixCoeff,Finset.sum_mul]

def tensorIndex (k l : ℕ) : Fin (k+1) × Fin (l+1) ≃ Fin ((k+1)*(l+1)-1+1) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    have hh : 0<(k+1)*(l+1) := Nat.mul_pos (by omega) (by omega)
    omega)

def tensorGenerators {k l : ℕ} (B : Fin d→Mat k) (C : Fin d→Mat l) :
    Fin d → Mat ((k+1)*(l+1)-1) :=
  fun i => Matrix.reindex (tensorIndex k l) (tensorIndex k l)
    (B i ⊗ₖ (1 : Mat l) + (1 : Mat k) ⊗ₖ C i)

theorem word_tensor_reindex {k l : ℕ} (B : Fin d→Mat k) (C : Fin d→Mat l) (w : W) :
    wordMatrix (tensorGenerators B C) w =
      Matrix.reindex (tensorIndex k l) (tensorIndex k l)
        (wordProd (fun x => B x ⊗ₖ (1 : Mat l) + (1 : Mat k) ⊗ₖ C x) w) := by
  let T := Matrix.reindexAlgEquiv ℂ ℂ (tensorIndex k l)
  have h (x : Fin d) : tensorGenerators B C x = T (B x ⊗ₖ (1 : Mat l) + (1 : Mat k) ⊗ₖ C x) := rfl
  change wordMatrix _ _ = T _
  induction w with
  | nil => simpa only [wordMatrix,wordProd,List.map_nil,List.prod_nil] using (map_one T).symm
  | cons x w IH =>
    change tensorGenerators B C x * wordMatrix (tensorGenerators B C) w =
      T ((_+_)*wordProd _ w)
    rw [map_mul,← h x,IH]

theorem matrixDev_tensor_product {k l : ℕ} (B : Fin d→Mat k) (C : Fin d→Mat l)
    (a b : Fin (k+1)) (c e : Fin (l+1)) (q : SignatureState d) :
    matrixDev B a b q.val 1 * matrixDev C c e q.val 1 =
      matrixDev (tensorGenerators B C) (tensorIndex k l (a,c)) (tensorIndex k l (b,e)) q.val 1 := by
  have hq := (entireProjective_iff _).mp q.property.1
  rw [wordDev_tsum _ _ _ _ hq, wordDev_tsum _ _ _ _ hq, wordDev_tsum _ _ _ _ hq]
  simp only [one_pow,mul_one]
  rw [shuffle_reindex_product B C a b c e _ hq q.property.2]
  apply tsum_congr
  intro w
  rw [word_tensor_reindex]
  simp [Matrix.reindex]

theorem scale_wordMatrix {k : ℕ} (B : Fin d→Mat k) (a : ℂ) (w : W) :
    wordMatrix (fun j => a • B j) w = a^w.length • wordMatrix B w := by
  induction w with
  | nil => simp [wordMatrix]
  | cons x w IH =>
    change (a • B x) * wordMatrix (fun j => a • B j) w =
      a^(w.length+1) • (B x * wordMatrix B w)
    rw [IH,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']

theorem matrixDev_scale {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1))
    (q : W→ℝ) (z : ℂ) : matrixDev (fun j => z • B j) a b q 1 = matrixDev B a b q z := by
  unfold matrixDev matrixCoeff
  simp only [one_pow,mul_one,scale_wordMatrix,List.length_ofFn,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply tsum_congr
  intro n
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem tensorGenerators_skew {k l : ℕ} (B : Fin d→Mat k) (C : Fin d→Mat l)
    (hB : ∀ i, (B i)ᴴ = -B i) (hC : ∀ i, (C i)ᴴ = -C i) (i : Fin d) :
    (tensorGenerators B C i)ᴴ = -tensorGenerators B C i := by
  ext a b
  simp only [tensorGenerators,Matrix.reindex,Matrix.submatrix_apply,Matrix.neg_apply,
    Matrix.conjTranspose_apply,AddEquiv.coe_mk,Equiv.coe_fn_mk,Matrix.add_apply,Matrix.kroneckerMap_apply]
  have hb := congrArg (fun M : Mat k => M ((tensorIndex k l).symm a).1 ((tensorIndex k l).symm b).1) (hB i)
  have hc := congrArg (fun M : Mat l => M ((tensorIndex k l).symm a).2 ((tensorIndex k l).symm b).2) (hC i)
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply] at hb hc
  have hOne {m : ℕ} (u v : Fin (m+1)) : star ((1 : Mat m) u v) = (1 : Mat m) v u := by
    by_cases e : u=v
    · subst v
      simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (Ne.symm e),star_zero]
  simp only [star_add,star_mul',hb,hc,hOne]
  ring

#print axioms matrixDev_tensor_product
#print axioms tensorGenerators_skew
end LyonsTransport
