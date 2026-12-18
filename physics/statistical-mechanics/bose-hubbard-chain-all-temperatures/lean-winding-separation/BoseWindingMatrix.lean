import WindingTilt
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open scoped BigOperators Matrix
open WindingTilt

namespace BoseWinding

abbrev M (L Q : ℕ) := Matrix (Config L Q) (Config L Q) ℝ

def left {L : ℕ} (j : Fin (L-1)) : Fin L := ⟨j.val, by omega⟩
def right {L : ℕ} (j : Fin (L-1)) : Fin L := ⟨j.val+1, by omega⟩

noncomputable def ordinaryHop {L Q : ℕ} (x y : Fin L) : M L Q :=
  hop x y 1 (fun n => Real.sqrt (((n x).val : ℝ)+1) * Real.sqrt ((n y).val : ℝ))

theorem valid_reverse {L Q : ℕ} {a b : Config L Q} {x y : Fin L} {w : ℕ} :
    Valid a b x y w ↔ Valid b a y x w := by
  constructor <;> intro h
  all_goals
    refine ⟨h.1.symm, fun z => ?_⟩
    have hh := h.2 z
    by_cases hz : z=x <;> by_cases hy : z=y <;> simp [hz,hy] at hh ⊢ <;> omega

theorem ordinaryHop_transpose {L Q : ℕ} (x y : Fin L) :
    (ordinaryHop x y : M L Q)ᵀ = ordinaryHop y x := by
  classical
  ext a b
  change (ordinaryHop x y : M L Q) b a = ordinaryHop y x a b
  by_cases h : Valid b a x y 1
  · simp only [ordinaryHop,hop,if_pos h,if_pos (valid_reverse.mp h)]
    have hx : ((b x).val : ℝ)=((a x).val : ℝ)+1 := by
      have hh := h.2 x
      simp [h.1] at hh
      exact_mod_cast hh
    have hy : ((a y).val : ℝ)=((b y).val : ℝ)+1 := by
      have hh := h.2 y
      simp [h.1.symm] at hh
      have hh' : (a y).val = (b y).val+1 := by omega
      exact_mod_cast hh'
    rw [← hx,← hy,mul_comm]
  · simp only [ordinaryHop,hop,if_neg h,if_neg (fun hh => h (valid_reverse.mpr hh))]

noncomputable def onsite {L Q : ℕ} (U μ : ℝ) : M L Q :=
  Matrix.diagonal fun n => ∑ x : Fin L,
    (U /2 * (n x).val * ((n x).val - (1:ℝ)) - μ*(n x).val)

noncomputable def H {L Q : ℕ} (U μ J : ℝ) : M L Q :=
  onsite U μ - J • ∑ j : Fin (L-1),
    ((ordinaryHop (right j) (left j) : M L Q) + ordinaryHop (left j) (right j))

noncomputable def tilted {L Q : ℕ} (κ U μ J : ℝ) : M L Q :=
  onsite U μ - J • ∑ j : Fin (L-1),
    (Real.exp κ • (ordinaryHop (right j) (left j) : M L Q) +
      Real.exp (-κ) • ordinaryHop (left j) (right j))

theorem tilt_onsite {L Q : ℕ} (κ U μ : ℝ) :
    (G κ : M L Q) * onsite U μ * G (-κ) = onsite U μ := by
  classical
  ext a b
  rw [tilt_entry]
  by_cases h : a=b
  · subst b; simp
  · simp [onsite,Matrix.diagonal_apply_ne _ h]

theorem actual_tilt {L Q : ℕ} (κ U μ J : ℝ) :
    (G κ : M L Q) * H U μ J * G (-κ) = tilted κ U μ J := by
  classical
  simp only [H,tilted,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_add,Matrix.add_mul,tilt_onsite]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  unfold ordinaryHop
  rw [tilt_neighbor _ _ _ rfl, tilt_neighbor_reverse _ _ _ rfl]

theorem onsite_transpose {L Q : ℕ} (U μ : ℝ) : (onsite U μ : M L Q)ᵀ = onsite U μ := by
  classical
  ext a b
  change onsite U μ b a = onsite U μ a b
  by_cases h : a=b
  · subst b; rfl
  · simp [onsite, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem actual_hermitian_part {L Q : ℕ} (κ U μ J : ℝ) :
    (1/2 : ℝ) • (tilted κ U μ J + (tilted κ U μ J : M L Q)ᵀ) =
       H U μ (J * Real.cosh κ) := by
  classical
  simp only [tilted,H,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_sum,
    Matrix.transpose_add,ordinaryHop_transpose, onsite_transpose]
  ext a b
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply]
  rw [Real.cosh_eq]
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end BoseWinding
