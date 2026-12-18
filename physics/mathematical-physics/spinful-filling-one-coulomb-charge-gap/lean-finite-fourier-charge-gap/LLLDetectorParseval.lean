import LLLActualCoulombCoefficient
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem weyl_mode_parseval_point {n : ℕ} (z : Fin (n+1) × Fin (n+1) → ℂ) :
    (∑ g : Fin (n+1) × Fin (n+1), ‖∑ b : Fin (n+1) × Fin (n+1),
      modePhase b.1 b.2 g.1 g.2 * z b‖^2) =
      ((n:ℝ)+1)^2 * ∑ b, ‖z b‖^2 := by
  let I := Fin (n+1) × Fin (n+1)
  let P := fun (b g : I) => modePhase b.1 b.2 g.1 g.2
  let S := fun g : I => ∑ b : I, P b g * z b
  have hh (b c : I) : (∑ g : I, (starRingEnd ℂ) (P b g) * P c g) =
      if b=c then (n+1:ℂ)^2 else 0 := by
    change (∑ g : Fin (n+1) × Fin (n+1), _) = _
    rw [Fintype.sum_prod_type]
    change (∑ s : Fin (n+1), ∑ t : Fin (n+1),
      (starRingEnd ℂ) (modePhase b.1 b.2 s t) * modePhase c.1 c.2 s t) = _
    rw [modePhase_orthogonality]
    have he : (b.1 = c.1 ∧ b.2 = c.2) ↔ b=c := ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    by_cases h : b=c <;> simp [h,he]
  have H : (∑ g : I, (starRingEnd ℂ) (S g)*S g) =
      (n+1:ℂ)^2 * (∑ b : I, (starRingEnd ℂ) (z b)*z b) := by
    unfold S
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    have E (c : I) :
        (∑ g : I, (starRingEnd ℂ) (P c g) * (starRingEnd ℂ) (z c) *
          (P b g * z b)) =
        ((starRingEnd ℂ) (z c)*z b) * ∑ g : I, (starRingEnd ℂ) (P c g)*P b g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    simp_rw [E,hh]
    simp [mul_ite]
    ring
  have nn (a : ℂ) : (starRingEnd ℂ) a * a = ((‖a‖^2 : ℝ):ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  simp_rw [nn] at H
  have hm : (n+1:ℂ)^2 = (((n:ℝ)+1)^2:ℝ) := by push_cast; rfl
  rw [hm,← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_mul] at H
  exact Complex.ofReal_injective H

#print axioms weyl_mode_parseval_point
end
end LLLCharge
