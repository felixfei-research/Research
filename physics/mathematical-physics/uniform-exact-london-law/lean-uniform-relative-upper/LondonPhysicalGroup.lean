import LondonCorrelatedTrial
open Metric Finset
open scoped BigOperators InnerProductSpace
namespace LondonUniform
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type*} [DecidableEq I]

theorem parity_pair_interaction_select
    (P : I → H ≃ₗᵢ[ℝ] H) (V : Finset I → Form H)
    (hV : ∀ e i, i ∉ e → ∀ x y,V e (P i x) (P i y)=V e x y)
    (e f : Finset I) (he : e.card=2) (hf : f.card=2) (hdf : e≠f)
    {Φ ψ : H} (hΦ : parityVec ∅ P Φ) (hψ : parityVec f P ψ) :
    V e Φ ψ=0 := by
  have hnot : ¬f ⊆ e := fun h => hdf (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨i,hi,hie⟩ := not_subset.1 hnot
  have h := hV e i hie Φ ψ
  rw [hΦ i,hψ i] at h
  simp [hi] at h
  linarith

theorem parity_trial_norm_squared
    (P : I → H ≃ₗᵢ[ℝ] H) (s : Finset (Finset I))
    (ψ : Finset I → H) (a : Finset I → ℝ) (Φ : H)
    (hΦ : parityVec ∅ P Φ) (hψ : ∀ e ∈ s,parityVec e P (ψ e))
    (hNonempty : ∀ e∈s,e≠∅) (hN : ‖Φ‖=1) :
    ‖Φ-(∑ e∈s,a e • ψ e)‖^2 = 1 + ∑ e∈s,a e^2*‖ψ e‖^2 := by
  let M : Form H  := innerₗ H
  have hM : ∀ i x y,M (P i x) (P i y)=M x y :=
    fun i x y => (P i).inner_map_map x y
  have ho : ∀ e∈s,∀ f∈s,e≠f → M (ψ e) (ψ f)=0 :=
    fun e he f hf hef => parity_forces_offdiag_zero P M hM e f hef (hψ e he) (hψ f hf)
  have hZ : ∀ e∈s, M Φ (ψ e)=0 :=
    fun e he => parity_forces_offdiag_zero P M hM ∅ e (Ne.symm (hNonempty e he)) hΦ (hψ e he)
  let Ξ := ∑ e∈s,a e • ψ e
  have hz : M Φ Ξ=0 := by
    unfold Ξ
    rw [map_sum]
    apply sum_eq_zero
    intro e he
    simp [hZ e he]
  have hs : ∀ x y,M x y=M y x := fun x y => real_inner_comm y x
  change ‖Φ-Ξ‖^2 = _
  rw [← real_inner_self_eq_norm_sq]
  change M (Φ-Ξ) (Φ-Ξ) = _
  rw [symmetric_form_subtract M hs,hz, mul_zero,sub_zero,
    show M Φ Φ = 1 by change ⟪Φ,Φ⟫_ℝ=1; rw [real_inner_self_eq_norm_sq,hN,one_pow]]
  unfold Ξ
  rw [diagonal_summed_form s ψ a M ho]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [show M (ψ e) (ψ e) = ‖ψ e‖^2 from real_inner_self_eq_norm_sq _]

theorem matched_local_pair_calibration {r a A V L D C ε α β : ℝ}
    (hr : 0<r) (ha : a=(r^3)⁻¹)
    (hCal : C-ε ≤ 2*D-L) (hA : A ≤ L+α)
    (hV : a*(D-β) ≤ V) :
    a^2*A-2*a*V ≤ -(C-ε-α-2*β)*a^2 := by
  have ha0 : 0≤a := by rw [ha]; positivity
  calc
    _ ≤ a^2*(L+α)-2*a*(a*(D-β)) := sub_le_sub
      (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hV (by positivity))
    _ = (L+α-2*(D-β))*a^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem normalization_retains_relative_group_gain
    (M : Form H) (Φ : H) {C δ W : ℝ} (hC : 0≤C) (hδ : 0≤δ) (hW : 0≤W)
    (hU : M Φ Φ ≤ -(C-δ)*W)
    (b : ℝ) (hb : 0≤b) (hn : ‖Φ‖^2 = 1+b) :
    let ψ := (Real.sqrt (1+b))⁻¹ • Φ
    ‖ψ‖=1 ∧ M ψ ψ ≤ -(C-δ-C*b)*W := by
  have hB : 0<1+b := by linarith
  let z := Real.sqrt (1+b)
  have hz : 0<z := Real.sqrt_pos.2 hB
  have hz2 : z^2=1+b := Real.sq_sqrt hB.le
  have hNorm : ‖Φ‖=z := (sq_eq_sq₀ (norm_nonneg _) hz.le).1 (hn.trans hz2.symm)
  change ‖z⁻¹ • Φ‖=1 ∧ M (z⁻¹ • Φ) (z⁻¹ • Φ) ≤ _
  refine ⟨?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hz.le),hNorm,inv_mul_cancel₀ hz.ne']
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    calc
      _ ≤ z⁻¹*(z⁻¹*(-(C-δ)*W)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hU (inv_nonneg.2 hz.le)) (inv_nonneg.2 hz.le)
      _ = (-(C-δ)*W)/(1+b) := by rw [← hz2,pow_two]; field_simp
      _ ≤ _ := by
        apply (div_le_iff₀ hB).2
        nlinarith [mul_nonneg (mul_nonneg hδ hb) hW, mul_nonneg (mul_nonneg hC (sq_nonneg b)) hW]

#print axioms parity_pair_interaction_select
#print axioms parity_trial_norm_squared
#print axioms normalization_retains_relative_group_gain
end
end LondonUniform
