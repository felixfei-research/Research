import WordRefresh
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open scoped BigOperators
namespace MZCompletion

abbrev Hidden (W : Type) (N : ℕ) := W × Fin N

noncomputable def tick {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ) :
    Matrix (Hidden W N) (Hidden W N) ℝ := MZ.kernel N p

theorem tick_nonneg {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) {p : W → ℝ}
    (hp : ∀ w, 0≤p w) (s t : Hidden W N) : 0 ≤ tick N p s t := by
  unfold tick MZ.kernel
  split <;> split <;> simp [hp]

theorem tick_row_one {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) {p : W → ℝ}
    (hp : ∑ w,p w=1) (s : Hidden W N) : ∑ t, tick N p s t = 1 := by
  simpa [tick,MZ.step,MZ.mean,hp] using MZ.kernel_action N p (fun _ _ => 1) s

theorem tick_pow_nonneg {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) {p : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) (k : ℕ) (s t : Hidden W N) : 0≤(tick N p ^ k) s t := by
  induction k generalizing s t with
  | zero => by_cases h : s=t <;> simp [Matrix.one_apply,h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih _ _) (tick_nonneg N hp _ _)

theorem positive_pow_trans {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) {p : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) {a b c : Hidden W N} {k l : ℕ}
    (hab : 0 < (tick N p ^ k) a b) (hbc : 0 < (tick N p ^ l) b c) :
    0 < (tick N p ^ (k+l)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact (mul_pos hab hbc).trans_le (Finset.single_le_sum
    (f := fun u => (tick N p ^ k) a u * (tick N p ^ l) u c)
    (fun u _ => mul_nonneg (tick_pow_nonneg N hp k a u) (tick_pow_nonneg N hp l u c))
    (Finset.mem_univ b))

theorem tick_advance {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) {p : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) (w : W) (i : Fin N) (k : ℕ) (hk : i.val+k<N) :
    0 < (tick N p ^ k) (w,i) (w,⟨i.val+k,hk⟩) := by
  induction k with
  | zero =>
    simpa [pow_zero] using (show (0:ℝ) < (1 : Matrix (Hidden W N) (Hidden W N) ℝ)
      (w,i) (w,i) by simp)
  | succ k ih =>
    have hmid : i.val+k<N := by omega
    have ha := ih hmid
    have hb : 0 < (tick N p ^ 1) (w,⟨i.val+k,hmid⟩) (w,⟨i.val+(k+1),hk⟩) := by
      simp [tick,MZ.kernel, Nat.add_assoc,hk]
    simpa using positive_pow_trans N hp ha hb

theorem tick_irreducible {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) {p : W → ℝ}
    (hp : ∀ w, 0 < p w) (a b : Hidden W N) :
    ∃ k : ℕ, 0 < (tick N p ^ k) a b := by
  let last : Fin N := ⟨N-1,by have := a.2.isLt; omega⟩
  let zero : Fin N := ⟨0, by have := b.2.isLt; omega⟩
  let k := last.val-a.2.val
  have hk : a.2.val+k<N := by dsimp [k,last]; have := a.2.isLt; omega
  have hl : (⟨a.2.val+k,hk⟩ : Fin N) = last := by
    apply Fin.ext
    dsimp [last,k]
    have := a.2.isLt
    omega
  have h1 := tick_advance N (fun w => (hp w).le) a.1 a.2 k hk
  rw [hl] at h1
  have hd : ¬ last.val+1 < N := by dsimp [last]; omega
  have h2 : 0 < (tick N p ^ 1) (a.1,last) (b.1,zero) := by
    simpa [tick,MZ.kernel,hd,zero] using hp b.1
  have h3 := tick_advance N (fun w => (hp w).le) b.1 zero b.2.val (by simpa [zero] using b.2.isLt)
  have h4 : (⟨zero.val+b.2.val,by simpa [zero] using b.2.isLt⟩ : Fin N) = b.2 := by
    apply Fin.ext
    simp [zero]
  rw [h4] at h3
  exact ⟨k+1+b.2.val, positive_pow_trans N (fun w => (hp w).le)
    (positive_pow_trans N (fun w => (hp w).le) h1 h2) h3⟩

end MZCompletion
