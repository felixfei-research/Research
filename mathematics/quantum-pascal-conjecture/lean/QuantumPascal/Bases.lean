import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Int.Basic

namespace QuantumPascal

variable {R : Type*} [CommRing R]

/-- Strong difference with the two outer positions at 0 and L. -/
def difference (f : ℤ → R) (L : ℤ) : R :=
  f 1 * f (L - 1) - f 0 * f L

/-- All valid one-step strong comparisons in the fixed-top rows (GK A.1). -/
def Rows (B : ℤ → ℤ → R) (pos : R → Prop) : Prop :=
  ∀ n x y : ℤ, 0 ≤ x → x+2 ≤ y → y ≤ n →
    pos (B n (x+1) * B n (y-1) - B n x * B n y)

/-- All valid one-step strong comparisons in the fixed-lower-index columns (GK A.2).
The running index counts the complementary rectangle side. -/
def Columns (B : ℤ → ℤ → R) (pos : R → Prop) : Prop :=
  ∀ k x y : ℤ, 0 ≤ k → 0 ≤ x → x+2 ≤ y →
    pos (B (k+(x+1)) k * B (k+(y-1)) k - B (k+x) k * B (k+y) k)

/-- A telescoping sum of one-step comparisons inside [A,T]. -/
theorem comparison_stride (pos : R → Prop) (z : ℤ → R)
    (h0 : pos 0) (hadd : ∀ {p q}, pos p → pos q → pos (p+q))
    (A T : ℤ) (c : ℕ) (hlen : A + 2*(c:ℤ) ≤ T)
    (hstep : ∀ x y : ℤ, A ≤ x → x+2 ≤ y → y ≤ T →
      pos (z (x+1) * z (y-1) - z x * z y)) :
    pos (z (A+c) * z (T-c) - z A * z T) := by
  induction c with
  | zero => simpa using h0
  | succ c ih =>
    have h := ih (by push_cast at hlen; omega)
    have s := hstep (A+c) (T-c) (by omega) (by push_cast at hlen; omega) (by omega)
    rw [Nat.cast_succ, show A + (↑c+1) = (A+↑c)+1 by ring,
      show T - (↑c+1) = (T-↑c)-1 by ring]
    convert hadd s h using 1; ring

def entry (B : ℤ → ℤ → R) (a b u v t : ℤ) : R :=
  B ((a+t*u)+(b-t*v)) (a+t*u)

def Rectangle (B : ℤ → ℤ → R) (pos : R → Prop) (u v : ℕ) : Prop :=
  ∀ a b L : ℤ, 0 ≤ a → L*(v:ℤ) ≤ b → 2 ≤ L →
    pos (difference (entry B a b u v) L)

theorem rectangle_zero (B : ℤ → ℤ → R) (pos : R → Prop)
    (h0 : pos 0) (hadd : ∀ {p q}, pos p → pos q → pos (p+q))
    (hc : Columns B pos) (v : ℕ) : Rectangle B pos 0 v := by
  intro a b L ha hb hL
  have h := comparison_stride pos (fun m => B (a+m) a) h0 hadd (b-L*v) b v
    (by nlinarith [mul_nonneg (show 0 ≤ L-2 by omega) (Int.natCast_nonneg v)])
    (fun x y hxy hsep _ => hc a x y ha (by omega) hsep)
  unfold difference entry
  simp only [Nat.cast_zero, mul_zero, add_zero, one_mul, zero_mul, sub_zero]
  rw [mul_comm (B (a + (b - ↑v)) a), mul_comm (B (a + b) a)]
  convert h using 1; ring_nf

theorem rectangle_equal (B : ℤ → ℤ → R) (pos : R → Prop)
    (h0 : pos 0) (hadd : ∀ {p q}, pos p → pos q → pos (p+q))
    (hr : Rows B pos) (u : ℕ) : Rectangle B pos u u := by
  intro a b L ha hb hL
  have h := comparison_stride pos (B (a+b)) h0 hadd a (a+L*u) u
    (by nlinarith [mul_nonneg (show 0 ≤ L-2 by omega) (Int.natCast_nonneg u)])
    (fun x y hx hsep hy => hr (a+b) x y (by omega) hsep (by omega))
  have he (t : ℤ) : entry B a b u u t = B (a+b) (a+t*u) := by
    unfold entry
    congr 1; ring
  simp only [difference, he, zero_mul, add_zero, one_mul]
  convert h using 1; ring_nf

theorem rectangle_swap (B : ℤ → ℤ → R) (pos : R → Prop)
    (symm : ∀ n k, B n k = B n (n-k)) (u v : ℕ) (h : Rectangle B pos u v) :
    Rectangle B pos v u := by
  intro a b L ha hb hL
  have base := h (b-L*u) (a+L*v) L (by omega) (by omega) hL
  have he (t : ℤ) :
      entry B (b-L*u) (a+L*v) u v t = entry B a b v u (L-t) := by
    unfold entry
    rw [symm _ (b-L*u+t*u)]
    congr 1 <;> ring
  unfold difference at *
  simp only [he, sub_sub_cancel, sub_zero, sub_self] at base
  rwa [mul_comm (entry B a b v u (L-1)), mul_comm (entry B a b v u L)] at base

end QuantumPascal
