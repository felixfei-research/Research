import MZUniform
import MZMoments

open scoped BigOperators Matrix Matrix.Norms.Operator
namespace MZCompletion

noncomputable def phi {W : Type} (N : ℕ) (p : W → ℝ) (x : Hidden W N) : ℝ :=
  p x.1 / N

noncomputable def expectation {W : Type} [Fintype W] (N : ℕ) (p : W → ℝ)
    (F : Hidden W N → ℝ) : ℝ := ∑ x, phi N p x* F x

theorem expectation_old {W : Type} [Fintype W] (N : ℕ) (p : W → ℝ) (f : W → ℕ → ℝ) :
    expectation N p (fun s => f s.1 s.2.val) = MZ.stationaryMean N p f := by
  rw [expectation,Fintype.sum_prod_type,Finset.sum_comm]
  unfold MZ.stationaryMean MZ.mean phi
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ w,p w*f w i)]
  simp only [Finset.sum_div,div_mul_eq_mul_div]

noncomputable def extend {W : Type} {N : ℕ} (F : Hidden W N → ℝ) (w : W) (i : ℕ) : ℝ :=
  if hi : i<N then F (w,⟨i,hi⟩) else 0

theorem tick_expectation {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hs : ∑ w,p w=1) (F : Hidden W N → ℝ) :
    expectation N p (tick N p *ᵥ F) = expectation N p F := by
  have he (s : Hidden W N) : extend F s.1 s.2.val = F s := by
    simp [extend,s.2.isLt]
  have hh (s : Hidden W N) : (tick N p *ᵥ F) s = MZ.step N p (extend F) s.1 s.2.val := by
    simpa only [Matrix.mulVec, dotProduct, tick, he] using MZ.kernel_action N p (extend F) s
  simpa only [← hh, he, ← expectation_old] using MZ.stationary_invariant N p hs (extend F)

theorem tick_pow_expectation {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hs : ∑ w,p w=1) (k : ℕ) (F : Hidden W N → ℝ) :
    expectation N p (tick N p ^ k *ᵥ F) = expectation N p F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, tick_expectation N p hs, ih]

theorem tick_pow_row_one {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hs : ∑ w,p w=1) (k : ℕ) (s : Hidden W N) : ∑ t,(tick N p ^ k) s t = 1 := by
  induction k generalizing s with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ',Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,ih,mul_one]
    exact tick_row_one N hs s

theorem tick_pow_label {W : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (g : Fin (d+1) → ℝ)
    (k : ℕ) (s : Hidden W (n+1)) :
    (tick (n+1) p ^ k *ᵥ (fun s : Hidden W (n+1) => g (word s.1 s.2))) s =
      MZ.advance (n+1) p k (extendLabel word g) s.1 s.2.val := by
  induction k generalizing s with
  | zero => simp [MZ.advance,extendLabel,s.2.isLt]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    have h := MZ.kernel_action (n+1) p (MZ.advance (n+1) p k (extendLabel word g)) s
    simp only [← ih, Matrix.mulVec, dotProduct] at h
    exact h

noncomputable def readoutCorr {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (f g : Fin (d+1) → ℝ) : ℝ :=
  expectation (n+1) p (fun s => f (word s.1 s.2)*
    (A *ᵥ (fun t : Hidden W (n+1) => g (word t.1 t.2))) s)

theorem readoutCorr_pow {W : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ)
    (f g : Fin (d+1) → ℝ) (k : ℕ) :
    readoutCorr word p (tick (n+1) p ^ k) f g =
      MZ.lag (n+1) p (extendLabel word f) (extendLabel word g) k := by
  unfold readoutCorr MZ.lag
  rw [← expectation_old]
  apply congrArg (expectation (n+1) p)
  funext s
  rw [tick_pow_label]
  simp [extendLabel,s.2.isLt]

end MZCompletion
