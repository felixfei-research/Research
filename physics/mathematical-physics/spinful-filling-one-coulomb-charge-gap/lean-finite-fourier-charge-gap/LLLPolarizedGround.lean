import LLLShiftErrorTransfer
open scoped BigOperators
namespace LLLCharge
noncomputable section

def polarizedMatrix {m : ℕ} (x : Fin (m+1) → spinOrb m) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  fun i j => if x i = (j,0) then 1 else 0

def polarizedFilled {m : ℕ} (x : Fin (m+1) → spinOrb m) : ℂ :=
  (polarizedMatrix x).det

theorem polarizedFilled_antisym (m : ℕ) : Antisymmetric (@polarizedFilled m) := by
  intro e x
  unfold polarizedFilled
  have H : polarizedMatrix (x ∘ e) = (polarizedMatrix x).submatrix e id := rfl
  rw [H,Matrix.det_permute]

theorem polarizedFilled_nonzero (m : ℕ) : polarizedFilled (fun j : Fin (m+1) => (j,0)) = 1 := by
  unfold polarizedFilled
  have H : polarizedMatrix (fun j : Fin (m+1) => (j,0)) = 1 := by
    ext i j
    have H : ((i,0):spinOrb m)=(j,0) ↔ i=j :=
      ⟨congrArg Prod.fst, fun h => Prod.ext h rfl⟩
    by_cases h : i=j <;> simp [polarizedMatrix,Matrix.one_apply,H,h]
  rw [H,Matrix.det_one]

theorem polarizedFilled_vanish_spin {m : ℕ} (x : Fin (m+1) → spinOrb m) (i : Fin (m+1))
    (hi : (x i).2≠0) : polarizedFilled x = 0 := by
  unfold polarizedFilled
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact if_neg (fun h => hi (congrArg Prod.snd h))

set_option maxHeartbeats 1000000 in
theorem polarizedFilled_traceless {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hA : A.trace=0) (x : Fin (m+1) → spinOrb m) :
    dGamma (spinMatrix A) polarizedFilled x = 0 := by
  classical
  by_cases hx : Function.Injective x
  · by_cases hs : ∀ i, (x i).2=0
    · have he : Function.Injective (fun i => (x i).1) := by
        intro i k h
        exact hx (Prod.ext h ((hs i).trans (hs k).symm))
      let E : Fin (m+1) ≃ Fin (m+1) := Equiv.ofBijective _ ⟨he,Finite.injective_iff_surjective.mp he⟩
      unfold dGamma
      have H (i : Fin (m+1)) :
          (∑ o : spinOrb m, spinMatrix A (x i) o * polarizedFilled (Function.update x i o)) =
          A (x i).1 (x i).1 * polarizedFilled x := by
        rw [Finset.sum_eq_single (x i)]
        · simp [spinMatrix]
        · intro o _ ho
          by_cases h : o.2 = 0
          · let k := E.symm o.1
            have hk : (x k).1 = o.1 := E.apply_symm_apply _
            have hk' : x k=o := Prod.ext hk ((hs k).trans h.symm)
            have hki : k≠i := fun H => ho (H ▸ hk'.symm)
            have hc : Function.update x i o i = Function.update x i o k := by
              rw [Function.update_self,Function.update_of_ne hki,hk']
            rw [antisym_zero_of_collision (polarizedFilled_antisym m) _ hki.symm hc,mul_zero]
          · have hh : (x i).2≠o.2 := by rw [hs]; exact Ne.symm h
            simp [spinMatrix,hh]
        · simp
      simp_rw [H,← Finset.sum_mul]
      have HT : (∑ i, A (x i).1 (x i).1) = A.trace :=
        Equiv.sum_comp E (fun i => A i i)
      rw [HT,hA,zero_mul]
    · obtain ⟨i,hi⟩ := not_forall.mp hs
      unfold dGamma
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro o _
      by_cases h : i=j
      · subst j
        by_cases h' : (x i).2=o.2
        · have ho : (Function.update x i o i).2≠0 := by simpa only [Function.update_self,← h'] using hi
          rw [polarizedFilled_vanish_spin _ i ho,mul_zero]
        · simp [spinMatrix,h']
      · have ho : (Function.update x j o i).2≠0 := by simpa [Function.update_of_ne h] using hi
        rw [polarizedFilled_vanish_spin _ i ho,mul_zero]
  · by_contra h
    apply hx
    intro i j hij
    by_contra hn
    exact h (antisym_zero_of_collision
      (dGamma_preserves_antisymmetry (spinMatrix A) (polarizedFilled_antisym m)) x hn hij)

theorem normalized_polarized_ground (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ ψ : (Fin (m+1) → spinOrb m) → ℂ, Antisymmetric ψ ∧
      (∑ x, ‖ψ x‖^2)=1 ∧ coulombSpinEnergy a ψ = 0 := by
  classical
  let S := ∑ x, ‖(@polarizedFilled m) x‖^2
  have hS : 0 < S := by
    apply (show (0:ℝ)<1 by norm_num).trans_le
    have H := Finset.single_le_sum (f := fun x => ‖(@polarizedFilled m) x‖^2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ (fun j : Fin (m+1) => (j,0)))
    simpa only [polarizedFilled_nonzero,norm_one,one_pow] using H
  let c : ℂ := ((Real.sqrt S)⁻¹ : ℝ)
  let ψ := fun x => c*(@polarizedFilled m) x
  have hψ : Antisymmetric ψ := by
    intro e x
    unfold ψ
    rw [polarizedFilled_antisym m e x]
    ring
  refine ⟨ψ,hψ,?_ ,?_⟩
  · unfold ψ
    simp only [norm_mul,mul_pow,← Finset.mul_sum]
    change ‖c‖^2*S = 1
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hS.le,inv_mul_cancel₀ hS.ne']
  · unfold coulombSpinEnergy coulombPointEnergy
    apply Finset.sum_eq_zero
    intro x _
    apply div_eq_zero_iff.mpr
    left
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b=0
    · simp [hb]
    · have Htrace : (magneticWeyl b.1 b.2).trace = 0 := by
        rw [magneticWeyl_trace,if_neg]
        intro h
        exact hb (Prod.ext h.1 h.2)
      have Hmode : spinDensityMode b ψ x = 0 := by
        change dGamma (spinMatrix (magneticWeyl b.1 b.2)) ψ x = 0
        have H := polarizedFilled_traceless (magneticWeyl b.1 b.2) Htrace x
        unfold dGamma at H
        unfold dGamma ψ
        simp_rw [mul_left_comm (_ : ℂ) c, ← Finset.mul_sum]
        rw [H,mul_zero]
      simp [hb,Hmode]

theorem coulombSpinEnergy_nonnegative {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (a : ℝ) (ψ : (I → spinOrb m) → ℂ) :
    0≤coulombSpinEnergy a ψ := by
  unfold coulombSpinEnergy coulombPointEnergy
  apply Finset.sum_nonneg
  intro x _
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro b _
  split
  · exact le_rfl
  · apply mul_nonneg _ (sq_nonneg _)
    apply tsum_nonneg
    intro z
    unfold coulombWeight physicalRadius
    positivity

#print axioms coulombSpinEnergy_nonnegative
#print axioms normalized_polarized_ground
#print axioms polarizedFilled_traceless
end
end LLLCharge
