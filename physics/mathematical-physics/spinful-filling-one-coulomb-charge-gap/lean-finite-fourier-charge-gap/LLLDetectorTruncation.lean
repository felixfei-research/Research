import LLLShiftErrorTransfer
open scoped BigOperators
namespace LLLCharge
noncomputable section

def orbitalRelabel (M : ℕ) [NeZero M] : ZMod M ≃ Fin M :=
  (centeredResidueEquiv M).trans (centeredRow M).symm

def residueSampledColumns (C : ℝ) (M : ℕ) [NeZero M] (L a : ℝ) :
    Matrix (ZMod M) (Fin (logWindow C M)) ℂ :=
  fun i j => sampledColumns C M L a (orbitalRelabel M i) j

theorem residueSampledColumns_apply {C : ℝ} {M : ℕ} [NeZero M] {L a : ℝ}
    (u : ZMod M) (j : Fin (logWindow C M)) :
    residueSampledColumns C M L a u j = (periodize L a j.val ((centeredResidue u:ℝ)*a):ℂ) := by
  rw [mul_comm]
  exact relabel_sampledColumns C L a u j

theorem residueSampledColumns_gram {C : ℝ} {M : ℕ} [NeZero M] {L a : ℝ} :
    (residueSampledColumns C M L a).conjTranspose * residueSampledColumns C M L a =
      actual_log_gram C M L a := by
  rw [← actual_sampledColumns_gram C M L a]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,residueSampledColumns]
  exact Equiv.sum_comp (orbitalRelabel M) (fun (p : Fin M) => star (sampledColumns C M L a p i) * sampledColumns C M L a p j)

theorem genuine_detector_truncation_error {r ρ D : ℝ}
    (hr : 0<r) (hρ : r<ρ) (hρ' : ρ<1) (hD : 0≤D) :
    ∃ K : ℝ, 0≤K ∧ ∀ (M : ℕ) [NeZero M] (L a : ℝ), 1≤L → 0<a →
      (M:ℝ)*a=L → ∀ (u v : ZMod M),
      let C := D/(-Real.log ρ)
      let U := residueSampledColumns C M L a
      ‖detectorEntry r L a u v -
        (U*Matrix.diagonal (fun j : Fin (logWindow C M) => (r:ℂ)^j.val)*U.conjTranspose) u v‖
          ≤ a*K*(M:ℝ)^(-D) := by
  obtain ⟨K,hK,H⟩ := actual_log_detector_tail_power hr hρ hρ' hD
  refine ⟨K,hK,?_⟩
  intro M _ L a hL ha hgrid u v C U
  let x := (centeredResidue u:ℝ)*a
  let y := (centeredResidue v:ℝ)*a
  have hx : |x|≤L/2 := by simpa [x,mul_comm] using centeredWindow_inside ha hgrid (centeredResidue_mem u)
  have hy : |y|≤L/2 := by simpa [y,mul_comm] using centeredWindow_inside ha hgrid (centeredResidue_mem v)
  let f := fun n : ℕ => ((r^n*periodize L a n x*periodize L a n y:ℝ):ℂ)
  let J := logWindow C M
  have hm : 1≤M := Nat.pos_of_ne_zero (NeZero.ne M)
  have H₀ (l : ℕ) : ‖f l‖ = r^l * |periodize L a l x*periodize L a l y| := by
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hr]
    ring
  obtain ⟨HS,Hbound⟩ := H M hm L a x y hL ha.le hx hy
  have HT : Summable (fun n => ‖f (n+J)‖) := by simpa [H₀,add_comm] using HS
  have HF : Summable f := (summable_nat_add_iff J).mp (Summable.of_norm HT)
  have E : (U*Matrix.diagonal (fun j : Fin J => (r:ℂ)^j.val)*U.conjTranspose) u v =
      ∑ j ∈ Finset.range J, f j := by
    rw [Matrix.mul_apply,← Fin.sum_univ_eq_sum_range f]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,U,residueSampledColumns_apply,
      ← starRingEnd_apply,Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f,x,y,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  change ‖(∑' n, f n) - _‖ ≤ _
  rw [E,← HF.sum_add_tsum_nat_add J,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm HT).trans (by simpa [H₀,add_comm] using Hbound)

#print axioms genuine_detector_truncation_error
end
end LLLCharge
