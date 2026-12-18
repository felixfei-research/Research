import BoseWindingMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

open scoped BigOperators Matrix.Norms.Operator Matrix
open WindingTilt
namespace BoseWinding

noncomputable def boundary {L Q : ℕ} (x y : Fin L) (w : ℕ) : M L Q :=
  hop x y w (fun _ => 1)

theorem valid_src_unique {L Q : ℕ} {a b c : Config L Q} {x y : Fin L} {w : ℕ}
    (h : Valid a b x y w) (h' : Valid a c x y w) : b=c := by
  funext z
  apply Fin.ext
  have h₁ := h.2 z
  have h₂ := h'.2 z
  omega

theorem valid_dst_unique {L Q : ℕ} {a b c : Config L Q} {x y : Fin L} {w : ℕ}
    (h : Valid b a x y w) (h' : Valid c a x y w) : b=c :=
  valid_src_unique (valid_reverse.mp h) (valid_reverse.mp h')

theorem boundary_transpose {L Q : ℕ} (x y : Fin L) (w : ℕ) :
    (boundary x y w : M L Q)ᵀ = boundary y x w := by
  classical
  ext a b
  change (boundary x y w : M L Q) b a = boundary y x w a b
  simp only [boundary,hop]
  rw [valid_reverse]

theorem boundary_contraction {L Q : ℕ} (x y : Fin L) (w : ℕ) :
    (1 - (boundary x y w : M L Q)ᵀ * boundary x y w).PosSemidef := by
  classical
  let f : Config L Q → ℝ := fun a => if ∃ z, Valid z a x y w then 0 else 1
  have heq : (1 - (boundary x y w : M L Q)ᵀ * boundary x y w) = Matrix.diagonal f := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hab : a=b
    · subst b
      by_cases hh : ∃ z, Valid z a x y w
      · obtain ⟨z,hz⟩ := hh
        rw [Finset.sum_eq_single z]
        · simp [boundary,hop,hz,f,show ∃ z, Valid z a x y w from ⟨z,hz⟩]
        · intro u _ hu
          have h' : ¬Valid u a x y w := fun hu' => hu (valid_dst_unique hu' hz)
          simp [boundary,hop,h']
        · simp
      · have h' : ∀ z, ¬Valid z a x y w := fun u hu => hh ⟨u,hu⟩
        simp [boundary,hop,h',f]
    · rw [Matrix.one_apply_ne hab,Matrix.diagonal_apply_ne _ hab]
      simp only [zero_sub,neg_eq_zero]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : Valid z a x y w
      · have h' : ¬Valid z b x y w := fun hb => hab (valid_src_unique hz hb)
        simp [boundary,hop,h']
      · simp [boundary,hop,hz]
  rw [heq]
  exact Matrix.PosSemidef.diagonal (fun a => by dsimp [f]; split <;> norm_num)

noncomputable def E {L Q : ℕ} (β : ℝ) (H₁ : M L Q) : M L Q :=
  NormedSpace.exp ℝ ((-β) • H₁)

theorem actual_H_transpose {L Q : ℕ} (U μ J : ℝ) :
    (H U μ J : M L Q)ᵀ = H U μ J := by
  simp only [H,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_sum,
    Matrix.transpose_add,ordinaryHop_transpose,onsite_transpose,add_comm]

theorem actual_heat_transpose {L Q : ℕ} (β U μ J : ℝ) :
    (E β (H U μ J : M L Q))ᵀ = E β (H U μ J) := by
  unfold E
  rw [← Matrix.exp_transpose,Matrix.transpose_smul,actual_H_transpose]

theorem trace_reverse_charges {L Q : ℕ} (β U μ J : ℝ) (x y : Fin L) (w : ℕ) :
    ((boundary x y w : M L Q) * E β (H U μ J)).trace =
       ((boundary y x w : M L Q) * E β (H U μ J)).trace := by
  rw [← Matrix.trace_transpose ((boundary x y w : M L Q) * E β (H U μ J)),
    Matrix.transpose_mul, boundary_transpose, actual_heat_transpose, Matrix.trace_mul_comm]

theorem tilted_heat {L Q : ℕ} (κ β U μ J : ℝ) :
    (G κ : M L Q) * E β (H U μ J) * G (-κ) = E β (tilted κ U μ J) := by
  classical
  let u : (M L Q)ˣ := ⟨G κ, G (-κ), inverse_gauge κ, by simpa using (inverse_gauge (L:=L) (Q:=Q) (-κ))⟩
  have he : (-β) • (tilted κ U μ J : M L Q) =
       (↑u : M L Q) * ((-β) • H U μ J) * (↑(u⁻¹) : M L Q) := by
    change _ = G κ * ((-β) • H U μ J) * G (-κ)
    rw [Matrix.mul_smul,Matrix.smul_mul,actual_tilt]
  unfold E
  rw [he, Matrix.exp_units_conj]
  rfl

theorem trace_conjugate {L Q : ℕ} (κ : ℝ) (A : M L Q) :
    (G κ * A * G (-κ)).trace = A.trace := by
  rw [Matrix.trace_mul_comm,← mul_assoc,show (G (-κ) : M L Q) * G κ = 1 by
    simpa using (inverse_gauge (L:=L) (Q:=Q) (-κ)),one_mul]

theorem actual_trace_tilt {L Q : ℕ} (κ β U μ J : ℝ) (x y : Fin L) (w : ℕ) :
    ((boundary x y w : M L Q) * E β (H U μ J)).trace =
      Real.exp (κ * ((((x.val:ℤ)-y.val)*w : ℤ) : ℝ)) *
       ((boundary x y w : M L Q) * E β (tilted κ U μ J)).trace := by
  let B : M L Q := boundary x y w
  let T : M L Q := E β (H U μ J)
  have inv : (G (-κ) : M L Q) * G κ = 1 := by
    simpa using (inverse_gauge (L:=L) (Q:=Q) (-κ))
  have hmul : G κ * (B * T) * G (-κ) =
      (G κ * B * G (-κ)) * (G κ * T * G (-κ)) := by
    calc
      _ = G κ * B * (T * G (-κ)) := by simp [mul_assoc]
      _ = G κ * B * ((G (-κ) * G κ) * (T * G (-κ))) := by rw [inv,one_mul]
      _ = _ := by simp [mul_assoc]
  have h := trace_conjugate κ (B*T)
  rw [hmul] at h
  have hB : G κ * B * G (-κ) = _ := tilt_hop κ x y w (fun _ => 1)
  rw [hB,show G κ * T * G (-κ) = E β (tilted κ U μ J) from tilted_heat κ β U μ J,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at h
  exact h.symm

end BoseWinding
