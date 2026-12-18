import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace WindingTilt

abbrev Config (L Q : ℕ) := Fin L → Fin (Q+1)
def charge {L Q : ℕ} (n : Config L Q) : ℤ :=
  ∑ z : Fin L, ((z.val:ℤ)+1)*(n z).val

def Valid {L Q : ℕ} (dst src : Config L Q) (x y : Fin L) (w : ℕ) : Prop :=
  x ≠ y ∧ ∀ z, (dst z).val = ((src z).val:ℤ) +
    (if z=x then (w:ℤ) else 0) - (if z=y then (w:ℤ) else 0)

theorem charge_change {L Q : ℕ} {dst src : Config L Q} {x y : Fin L} {w : ℕ}
    (h : Valid dst src x y w) :
    charge dst - charge src = ((x.val:ℤ) - y.val)*w := by
  classical
  unfold charge
  simp_rw [h.2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

noncomputable def hop {L Q : ℕ} (x y : Fin L) (w : ℕ)
    (amp : Config L Q → ℝ) : Matrix (Config L Q) (Config L Q) ℝ :=
  fun a b => open Classical in if Valid a b x y w then amp b else 0

noncomputable def G {L Q : ℕ} (κ : ℝ) : Matrix (Config L Q) (Config L Q) ℝ :=
  Matrix.diagonal fun n => Real.exp (κ * charge n)

theorem tilt_entry {L Q : ℕ} (κ : ℝ)
    (H : Matrix (Config L Q) (Config L Q) ℝ) (a b : Config L Q) :
    ((G κ * H * G (-κ)) : Matrix (Config L Q) (Config L Q) ℝ) a b =
      Real.exp (κ * ((charge a - charge b : ℤ) : ℝ)) * H a b := by
  classical
  simp only [G, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem inverse_gauge {L Q : ℕ} (κ : ℝ) :
    (G κ : Matrix (Config L Q) (Config L Q) ℝ) * G (-κ) = 1 := by
  classical
  rw [G, G, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← Real.exp_add]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem tilt_hop {L Q : ℕ} (κ : ℝ) (x y : Fin L) (w : ℕ)
    (amp : Config L Q → ℝ) :
    G κ * hop x y w amp * G (-κ) =
      Real.exp (κ * ((((x.val:ℤ)-y.val)*w : ℤ) : ℝ)) • hop x y w amp := by
  classical
  ext a b
  rw [tilt_entry]
  simp only [Matrix.smul_apply, smul_eq_mul, hop]
  split
  · rename_i h
    have hc := congrArg (fun n : ℤ => (n:ℝ)) (charge_change h)
    push_cast at hc
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [hc]
  · simp

theorem tilt_neighbor {L Q : ℕ} (κ : ℝ) (x y : Fin L)
    (h : y.val+1=x.val) (amp : Config L Q → ℝ) :
    G κ * hop x y 1 amp * G (-κ) = Real.exp κ • hop x y 1 amp := by
  rw [tilt_hop]
  have hh : (x.val:ℤ)-y.val = 1 := by omega
  rw [hh]; simp

theorem tilt_endpoint {L Q : ℕ} (κ : ℝ) (x y : Fin L)
    (hx : x.val=0) (hy : y.val+1=L) (w : ℕ) (amp : Config L Q → ℝ) :
    G κ * hop x y w amp * G (-κ) =
      Real.exp (-κ * w * ((L:ℝ)-1)) • hop x y w amp := by
  rw [tilt_hop]
  have hh : (x.val:ℤ)-y.val = -((L:ℤ)-1) := by omega
  rw [hh]
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  congr 2
  ring

theorem tilt_neighbor_reverse {L Q : ℕ} (κ : ℝ) (x y : Fin L)
    (h : x.val+1=y.val) (amp : Config L Q → ℝ) :
    G κ * hop x y 1 amp * G (-κ) = Real.exp (-κ) • hop x y 1 amp := by
  rw [tilt_hop]
  have hh : (x.val:ℤ)-y.val = -1 := by omega
  rw [hh]
  simp

theorem donor_infeasible {L Q : ℕ} (x y : Fin L) (w : ℕ)
    (amp : Config L Q → ℝ) (a b : Config L Q) (h : (b y).val < w) :
    hop x y w amp a b = 0 := by
  classical
  unfold hop
  apply if_neg
  intro hv
  have hp := hv.2 y
  simp [Ne.symm hv.1] at hp
  omega

theorem recipient_infeasible {L Q : ℕ} (x y : Fin L) (w : ℕ)
    (amp : Config L Q → ℝ) (a b : Config L Q) (h : Q < (b x).val + w) :
    hop x y w amp a b = 0 := by
  classical
  unfold hop
  apply if_neg
  intro hv
  have hp := hv.2 x
  simp [hv.1] at hp
  have hb := (a x).isLt
  omega

end WindingTilt
#print axioms WindingTilt.inverse_gauge
#print axioms WindingTilt.tilt_neighbor
#print axioms WindingTilt.tilt_neighbor_reverse
#print axioms WindingTilt.tilt_endpoint
#print axioms WindingTilt.donor_infeasible
#print axioms WindingTilt.recipient_infeasible
