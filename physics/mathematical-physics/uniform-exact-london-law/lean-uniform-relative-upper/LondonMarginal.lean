import LondonGroupTrialUpper
open MeasureTheory Set Filter Finset
open scoped BigOperators InnerProductSpace
namespace LondonUniform
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type*} [DecidableEq I]

theorem pointwise_parity_trace_zero (P : I → H ≃ₗᵢ[ℝ] H) (D : Form H)
    (e f : Finset I) {ψ φ : H} (hψ : parityVec e P ψ) (hφ : parityVec f P φ)
    {j : I} (h : ¬(j∈e ↔ j∈f)) (hD : D (P j ψ) (P j φ)=D ψ φ) :
    D ψ φ=0 := by
  rw [hψ j,hφ j] at hD
  by_cases he : j∈e <;> by_cases hf : j∈f
  · exact False.elim (h (iff_of_true he hf))
  · simp [he,hf] at hD; linarith
  · simp [he,hf] at hD; linarith
  · exact False.elim (h (iff_of_false he hf))

theorem differing_pair_parity_outside_site (e f : Finset I) (i : I)
    (he : e.card=2) (hf : f.card=2) (h : e≠f) :
    ∃ j, j≠i ∧ ¬(j∈e ↔ j∈f) := by
  classical
  have hnot : ¬ e⊆f := fun hsub => h (eq_of_subset_of_card_le hsub (by omega))
  have hnot' : ¬ f⊆e := fun hsub => h (eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨j,hj,hjf⟩ := Finset.not_subset.1 hnot
  obtain ⟨k,hk,hke⟩ := Finset.not_subset.1 hnot'
  by_cases hji : j=i
  · refine ⟨k,?_, fun hh=>hke (hh.2 hk)⟩
    exact fun hki => hke (hki.symm ▸ hji ▸ hj)
  · exact ⟨j,hji,fun hh=>hjf (hh.1 hj)⟩

theorem normalized_pair_trial_site_density (P : I→H ≃ₗᵢ[ℝ] H)
    (s : Finset (Finset I)) (a : Finset I→ℝ) (Φ : H) (ψ : Finset I→H) (i : I)
    (hSet : ∀ e∈s,e.card=2)
    (hΦ : parityVec ∅ P Φ) (hψ : ∀ e∈s,parityVec e P (ψ e))
    (D : Form H) (hSym : ∀ x y,D x y=D y x)
    (hInv : ∀ j≠i,∀ x y,D (P j x) (P j y)=D x y)
    (hTraceOutside : ∀ e∈s,i∉e → D (ψ e) (ψ e)=‖ψ e‖^2*D Φ Φ) :
    let Ξ := ∑ e∈s,a e • ψ e
    let b := ‖Ξ‖^2
    let Ψ := (Real.sqrt (1+b))⁻¹ • (Φ-Ξ)
    D Ψ Ψ-D Φ Φ =
      (1+b)⁻¹ * ∑ e∈s.filter (fun e=>i∈e), (a e)^2*(D (ψ e) (ψ e)-‖ψ e‖^2*D Φ Φ) := by
  let Ξ := ∑ e∈s,a e • ψ e
  let b := ‖Ξ‖^2
  have hb : 0≤b := sq_nonneg _
  have hn : b=∑ e∈s,a e^2*‖ψ e‖^2 := parity_excitation_norm_squared P s ψ a hψ
  have ho e (he : e∈s) f (hf : f∈s) (hef : e≠f) : D (ψ e) (ψ f)=0 := by
    obtain ⟨j,hji,hj⟩ := differing_pair_parity_outside_site e f i (hSet e he) (hSet f hf) hef
    exact pointwise_parity_trace_zero P D e f (hψ e he) (hψ f hf) hj (hInv j hji _ _)
  have hground e (he : e∈s) : D Φ (ψ e)=0 := by
    have hnon : (e.erase i).Nonempty := by
      apply Finset.card_pos.1
      by_cases hi : i∈e
      · rw [card_erase_of_mem hi,hSet e he]; decide
      · rw [erase_eq_of_notMem hi,hSet e he]; decide
    obtain ⟨j,hj⟩ := hnon
    have hh := mem_erase.1 hj
    exact pointwise_parity_trace_zero P D ∅ e hΦ (hψ e he)
      (fun h => notMem_empty _ (h.2 hh.2)) (hInv j hh.1 _ _)
  have h0 : D Φ Ξ=0 := by
    unfold Ξ
    rw [map_sum]
    apply sum_eq_zero
    intro e he
    simp [hground e he]
  have hVal : D (Φ-Ξ) (Φ-Ξ)=D Φ Φ+∑ e∈s,a e^2*D (ψ e) (ψ e) := by
    rw [symmetric_form_subtract D hSym,h0,mul_zero,sub_zero]
    unfold Ξ
    rw [diagonal_summed_form s ψ a D ho]
  have hb' : 0<1+b := by linarith
  let k := Real.sqrt (1+b)
  have hk : 0<k := Real.sqrt_pos.2 hb'
  have hsquare : k^2=1+b := Real.sq_sqrt hb'.le
  change D (k⁻¹ • (Φ-Ξ)) (k⁻¹ • (Φ-Ξ))-D Φ Φ = _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [hVal]
  have hd : k⁻¹*k⁻¹ = (1+b)⁻¹ := by rw [← pow_two,inv_pow,hsquare]
  rw [← mul_assoc,hd]
  have hsupp :
      (∑ e∈s,a e^2*(D (ψ e) (ψ e)-‖ψ e‖^2*D Φ Φ)) =
        ∑ e∈s.filter (fun e=>i∈e), a e^2*(D (ψ e) (ψ e)-‖ψ e‖^2*D Φ Φ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    by_cases hi : i∈e
    · simp [hi]
    · simp [hi,hTraceOutside e he hi]
  rw [← hsupp]
  simp_rw [mul_sub,← mul_assoc]
  rw [sum_sub_distrib,← sum_mul,← hn]
  field_simp
  <;> ring

#print axioms differing_pair_parity_outside_site
#print axioms normalized_pair_trial_site_density
end
end LondonUniform
