import LLLSpinDetectorParseval
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem spinDensityMode_zero {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : (I → spinOrb n) → ℂ) (x : I → spinOrb n) :
    spinDensityMode (0 : Fin (n+1) × Fin (n+1)) ψ x = (Fintype.card I : ℂ)*ψ x := by
  have H : magneticWeyl (0 : Fin (n+1)) 0 = 1 := by
    ext i j
    simp [magneticWeyl,Matrix.one_apply,eq_comm]
  unfold spinDensityMode
  change dGamma (spinMatrix (magneticWeyl (0 : Fin (n+1)) 0)) ψ x = _
  rw [H,spinMatrix_one,dGamma_identity]

def coulombPointEnergy {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (ψ : (I → spinOrb n) → ℂ) (x : I → spinOrb n) : ℝ :=
  (∑ b : Fin (n+1) × Fin (n+1), if b=0 then 0 else
    classCoulombWeight (M:=n+1) a b.1 b.2 * ‖spinDensityMode b ψ x‖^2) /
        (4*Real.pi*((n:ℝ)+1))

set_option maxHeartbeats 1000000 in
theorem actual_spin_detector_coulomb_point_upper {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ C : ℝ, ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (a L : ℝ),
      0<a → 1≤L → ((n+1:ℕ):ℝ)*a=L → ((n+1:ℕ):ℝ)*a^2=2*Real.pi →
      ∀ (ψ : (I → spinOrb n) → ℂ) (x : I → spinOrb n),
      let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := detectorEntry (M:=n+1) r L a
      (∑ g, ‖detectorShiftTerm A ψ g x‖^2) / ((n:ℝ)+1)^2 ≤
        ‖A.trace * ((Fintype.card I : ℂ)/(n+1)-1) * ψ x‖^2 +
          C/((n:ℝ)+1) * coulombPointEnergy a ψ x := by
  obtain ⟨C,HC⟩ := actual_folded_Coulomb_coefficient hr hr'
  refine ⟨(4*Real.pi)*C,?_⟩
  intro n I _ _ a L ha hL hg harea ψ x A
  let c := fun b : Fin (n+1) × Fin (n+1) => foldedDetectorCoefficient (M:=n+1) r a b.1 b.2
  let V := fun b : Fin (n+1) × Fin (n+1) =>
    if b=0 then 0 else classCoulombWeight (M:=n+1) a b.1 b.2 * ‖spinDensityMode b ψ x‖^2
  let Z := ‖A.trace * ((Fintype.card I : ℂ)/(n+1)-1) * ψ x‖^2
  rw [actual_spin_detector_parseval hr hr' ha hL hg harea]
  change (((n:ℝ)+1)^2 * ∑ b, ‖c b * spinDensityMode b ψ x -
    if b=0 then A.trace*ψ x else 0‖^2) / ((n:ℝ)+1)^2 ≤ _
  rw [mul_comm (((n:ℝ)+1)^2),mul_div_cancel_right₀ _ (by positivity)]
  have ht : A.trace = c 0*(n+1) := actual_detector_fin_trace hr hr' ha hL hg harea
  have hN : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hz : c 0 * spinDensityMode 0 ψ x - A.trace*ψ x =
      A.trace*((Fintype.card I : ℂ)/(n+1)-1)*ψ x := by
    rw [spinDensityMode_zero,ht]
    field_simp
  have HB (b : Fin (n+1) × Fin (n+1)) :
      ‖c b * spinDensityMode b ψ x - if b=0 then A.trace*ψ x else 0‖^2 ≤
      (if b=0 then Z else 0) + C/((n:ℝ)+1)^2 * V b := by
    by_cases hb : b=0
    · subst b
      simp [V,Z,hz]
    · simp only [hb,if_false,sub_zero,zero_add,norm_mul,mul_pow,V]
      have hb' : ((b.1 : ZMod (n+1)),(b.2 : ZMod (n+1))) ≠ 0 := hb
      have K := HC (n+1) a L ha hL hg b.1 b.2 hb'
      push_cast at K
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right K (sq_nonneg _)
  refine (Finset.sum_le_sum (fun b _ => HB b)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change Z + C/((n:ℝ)+1)^2 * (∑ b, V b) =
    Z + ((4*Real.pi)*C)/((n:ℝ)+1) * ((∑ b, V b)/(4*Real.pi*((n:ℝ)+1)))
  have hp := Real.pi_pos.ne'
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  congr 1
  field_simp

def coulombSpinEnergy {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (a : ℝ) (ψ : (I → spinOrb n) → ℂ) : ℝ :=
  ∑ x, coulombPointEnergy a ψ x

set_option maxHeartbeats 1000000 in
theorem actual_spin_detector_coulomb_upper {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ C : ℝ, ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (a L : ℝ),
      0<a → 1≤L → ((n+1:ℕ):ℝ)*a=L → ((n+1:ℕ):ℝ)*a^2=2*Real.pi →
      ∀ ψ : (I → spinOrb n) → ℂ,
      (∑ x, ‖ψ x‖^2) = 1 →
      let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := detectorEntry (M:=n+1) r L a
      (∑ g, ∑ x, ‖detectorShiftTerm A ψ g x‖^2) / ((n:ℝ)+1)^2 ≤
        ‖A.trace * ((Fintype.card I : ℂ)/(n+1)-1)‖^2 +
          C/((n:ℝ)+1) * coulombSpinEnergy a ψ := by
  obtain ⟨C,HC⟩ := actual_spin_detector_coulomb_point_upper hr hr'
  refine ⟨C,?_⟩
  intro n I _ _ a L ha hL hg harea ψ hn A
  rw [Finset.sum_comm,Finset.sum_div]
  refine (Finset.sum_le_sum (fun x _ => HC n I a L ha hL hg harea ψ x)).trans_eq ?_
  simp only [Finset.sum_add_distrib,norm_mul,mul_pow,← Finset.mul_sum,hn,mul_one,coulombSpinEnergy]
  rfl

#print axioms actual_spin_detector_coulomb_upper
#print axioms actual_spin_detector_coulomb_point_upper
end
end LLLCharge
