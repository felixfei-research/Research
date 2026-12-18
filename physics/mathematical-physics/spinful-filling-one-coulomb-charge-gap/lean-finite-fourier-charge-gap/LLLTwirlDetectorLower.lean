import LLLWeylUnitary
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem shifted_trace {m : ℕ} (B : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (g : Fin (m+1) × Fin (m+1)) : (shifted B g.1 g.2).trace=B.trace := by
  rw [← conjugation_shift, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    magneticWeyl_left_unitary, Matrix.one_mul]

theorem centered_spin_twirl {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (ψ : (I → spinOrb m) → ℂ)
    (x : I → spinOrb m) :
    (∑ g : Fin (m+1) × Fin (m+1), centeredSpinDetector (shifted B g.1 g.2) ψ x) =
      ((m+1:ℂ)*B.trace*((Fintype.card I:ℂ)-(m+1)))*ψ x := by
  classical
  have HM : (∑ g : Fin (m+1) × Fin (m+1), spinMatrix (shifted B g.1 g.2)) =
      Matrix.diagonal (fun _ : spinOrb m => (m+1:ℂ)*B.trace) := by
    ext i j
    simp only [Matrix.sum_apply]
    unfold spinMatrix
    by_cases hs : i.2=j.2
    · simp only [hs,if_true,Matrix.diagonal_apply]
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      rw [exact_magnetic_twirl]
      have E : i=j ↔ i.1=j.1 :=
        ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h hs⟩
      by_cases h : i.1=j.1 <;> simp [h,E,Matrix.trace,Matrix.diag]
    · have h : i≠j := fun H => hs (congrArg Prod.snd H)
      simp [hs,h,Matrix.diagonal_apply]
  have HD : (∑ g : Fin (m+1) × Fin (m+1), dGamma (spinMatrix (shifted B g.1 g.2)) ψ x) =
      dGamma (Matrix.diagonal (fun _ : spinOrb m => (m+1:ℂ)*B.trace)) ψ x := by
    rw [← HM]
    simp only [dGamma,Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  unfold centeredSpinDetector
  rw [Finset.sum_sub_distrib, HD, dGamma_diagonal]
  simp only [shifted_trace,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_succ]
  ring

theorem shifted_conjugate_detector_average_lower {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hW : W*W.conjTranspose=1)
    (hW' : W.conjTranspose*W=1) {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ)
    (hn : (∑ x, ‖ψ x‖^2)=1)
    (J : ℕ) {r : ℝ} (hr : 0<r) (hr' : r<1/2) :
    let B := W*weightedDiagonal m r J*W.conjTranspose
    ‖(m+1:ℂ)*(B*B).trace*((Fintype.card I:ℂ)-(m+1))‖ ≤
       occupationConst r * ∑ g : Fin (m+1) × Fin (m+1), ∑ x, ‖detectorShiftTerm B ψ g x‖^2 := by
  intro B
  let G := Fin (m+1) × Fin (m+1)
  let v := fun g : G => centeredSpinDetector (shifted (B*B) g.1 g.2) ψ
  have Hsum : (∑ g : G, finitePair ψ (v g)) =
      (m+1:ℂ)*(B*B).trace*((Fintype.card I:ℂ)-(m+1)) := by
    unfold finitePair
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have E (x : I → spinOrb m) : (∑ g : G, v g x) =
        ((m+1:ℂ)*(B*B).trace*((Fintype.card I:ℂ)-(m+1)))*ψ x :=
      centered_spin_twirl (B*B) ψ x
    simp_rw [E]
    let t := (m+1:ℂ)*(B*B).trace*((Fintype.card I:ℂ)-(m+1))
    change (∑ x, (starRingEnd ℂ) (ψ x) * (t * ψ x)) = t
    have HH (x : I → spinOrb m) :
        (starRingEnd ℂ) (ψ x) * (t * ψ x) = t * ((starRingEnd ℂ) (ψ x)*ψ x) := by ring
    simp_rw [HH, ← Finset.mul_sum]
    have h := finitePair_self ψ
    rw [hn,Complex.ofReal_one] at h
    change (∑ x, (starRingEnd ℂ) (ψ x) * ψ x) = 1 at h
    rw [h,mul_one]
  rw [← Hsum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
  let U := magneticWeyl g.1 g.2
  have hU : U*U.conjTranspose=1 := magneticWeyl_right_unitary g.1 g.2
  have hU' : U.conjTranspose*U=1 := magneticWeyl_left_unitary g.1 g.2
  have hu (D : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) :
      shifted D g.1 g.2 = U*D*U.conjTranspose := (conjugation_shift _ _ D).symm
  let Q := U*W
  have hQ : Q*Q.conjTranspose=1 := by
    unfold Q
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc U,← Matrix.mul_assoc W,hW,Matrix.one_mul,hU]
  have hQ' : Q.conjTranspose*Q=1 := Matrix.mul_eq_one_comm.mp hQ
  have hb : shifted B g.1 g.2 = Q*weightedDiagonal m r J*Q.conjTranspose := by
    rw [hu]
    unfold Q B
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hs : shifted (B*B) g.1 g.2 = shifted B g.1 g.2 * shifted B g.1 g.2 := by
    rw [hu,hu]
    calc
      _ = (U*B)*(U.conjTranspose*U)*B*U.conjTranspose := by rw [hU',Matrix.mul_one, ← Matrix.mul_assoc U B B]
      _ = _ := by simp only [Matrix.mul_assoc]
  have H := conjugate_detector_expectation Q hQ hQ' hψ J hr hr'
  change ‖finitePair ψ (v g)‖ ≤ _
  unfold v
  rw [hs]
  have ht : centeredSpinDetector (shifted B g.1 g.2) ψ = detectorShiftTerm B ψ g := by
    funext x
    simp [centeredSpinDetector,detectorShiftTerm,shifted_trace]
  simp_rw [← ht, hb]
  exact H

#print axioms centered_spin_twirl
#print axioms shifted_conjugate_detector_average_lower
end
end LLLCharge
