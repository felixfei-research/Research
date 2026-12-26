import KleinGordonGermTriangularBound

open Finset
open scoped BigOperators
namespace KGActual

/-- Exact large-coordinate partition for each full odd-fold simplex, independent
of the fold degree. If one coordinate exceeds the threshold, it is unique and
the sum of all the small coordinates is less than one quarter. -/
theorem simplex_first_resonance_partition {j : ℕ} (t : Fin j → ℝ)
    (ht : ∀ i,0≤t i) (hsum : ∑ i,t i=1) :
    (∀ i,t i≤3/4) ∨ ∃ i, 3/4<t i ∧
      (∀ k, 3/4<t k → k=i) ∧ (∑ k ∈ (Finset.univ.erase i),t k)<1/4 := by
  by_cases h : ∀ i,t i≤3/4
  · exact Or.inl h
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hsum' := Finset.sum_erase_add Finset.univ t (Finset.mem_univ i)
    rw [hsum] at hsum'
    have hrest : (∑ k ∈ Finset.univ.erase i,t k)<1/4 := by linarith
    refine Or.inr ⟨i,hi,?_,hrest⟩
    intro k hk
    by_contra hki
    have hmem : k∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩
    have hh := Finset.single_le_sum (fun r _=>ht r) hmem
    linarith

theorem simplex_interior_arguments {j : ℕ} (t : Fin j → ℝ)
    (ht : ∀ i,0≤t i) (hsmall : ∀ i,t i≤3/4)
    (μ : ℝ) (_hμ : 0<μ) (ξ : ℂ) (hξ : ‖ξ‖<4*μ/3) (i : Fin j) :
    ‖(t i:ℂ)*ξ‖<μ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ht i)]
  have h := hsmall i
  calc
    _ ≤ (3/4)*‖ξ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ < _ := by linarith

/-- On the large-coordinate piece each remaining argument is below μ, so it
belongs to the uncontinued disk germ throughout the local first-resonance disk. -/
theorem simplex_small_other_arguments {j : ℕ} (t : Fin j → ℝ)
    (ht : ∀ i,0≤t i) (hsum : ∑ i,t i=1) (i : Fin j) (hi : 3/4<t i)
    (μ : ℝ) (hμ : 0<μ) (ξ : ℂ) (hξ : ‖ξ‖<4*μ/3) (k : Fin j) (hk : k≠i) :
    ‖(t k:ℂ)*ξ‖<μ := by
  have hsum' := Finset.sum_erase_add Finset.univ t (Finset.mem_univ i)
  rw [hsum] at hsum'
  have hmem : k∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩
  have hh := Finset.single_le_sum (fun r _=>ht r) hmem
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ht k)]
  calc
    _ ≤ (1/4)*‖ξ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < _ := by linarith

/-- Exact first-resonance subtraction for the full source value G(μ), without
any hypothesis that the field is meromorphic. This is the algebraic pole
subtraction used after establishing the source modulus estimate. -/
theorem first_resonance_pole_identity (μ : ℝ) (hμ : 0<μ) (ξ G Gμ : ℂ)
    (hξm : ξ≠(μ:ℂ)) (hξp : ξ≠-(μ:ℂ)) :
    G/(ξ^2-(μ:ℂ)^2)-Gμ/(2*(μ:ℂ)*(ξ-(μ:ℂ))) =
      (G-Gμ)/((ξ-(μ:ℂ))*(ξ+(μ:ℂ)))-Gμ/(2*(μ:ℂ)*(ξ+(μ:ℂ))) := by
  have hm0 : (μ:ℂ)≠0 := by exact_mod_cast hμ.ne'
  have hn1 : ξ-(μ:ℂ)≠0 := sub_ne_zero.mpr hξm
  have hn2 : ξ+(μ:ℂ)≠0 := by
    intro h
    exact hξp (eq_neg_of_add_eq_zero_left h)
  rw [show ξ^2-(μ:ℂ)^2=(ξ-(μ:ℂ))*(ξ+(μ:ℂ)) by ring]
  field_simp [hm0,hn1,hn2]
  ring

theorem first_resonance_plus_lower (μ : ℝ) (hμ : 0<μ) (ξ : ℂ)
    (hr : ‖ξ-(μ:ℂ)‖≤μ/2) : 3*μ/2≤‖ξ+(μ:ℂ)‖ := by
  have hh := norm_sub_le (ξ+(μ:ℂ)) (ξ-(μ:ℂ))
  have he : ξ+(μ:ℂ)-(ξ-(μ:ℂ))=(2*μ:ℝ) := by push_cast;ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hh
  linarith

/-- The decisive local remainder bound from the first-resonance source modulus.
It allows logarithmic growth in L, not meromorphicity of the Borel field. -/
theorem first_resonance_pole_remainder (μ C L : ℝ) (hμ : 0<μ) (hC : 0≤C) (hL : 0≤L)
    (ξ G Gμ : ℂ) (hm : ξ≠(μ:ℂ)) (hr : ‖ξ-(μ:ℂ)‖≤μ/2)
    (hmod : ‖G-Gμ‖≤C*‖ξ-(μ:ℂ)‖*L) :
    ‖G/(ξ^2-(μ:ℂ)^2)-Gμ/(2*(μ:ℂ)*(ξ-(μ:ℂ)))‖ ≤
      2*C*L/(3*μ)+‖Gμ‖/(3*μ^2) := by
  have hb := first_resonance_plus_lower μ hμ ξ hr
  have hp : 0<‖ξ+(μ:ℂ)‖ := (by positivity : 0<3*μ/2).trans_le hb
  have hn : ξ≠-(μ:ℂ) := by
    intro he
    rw [he,neg_add_cancel,norm_zero] at hp
    linarith
  have hδ : 0<‖ξ-(μ:ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hm)
  rw [first_resonance_pole_identity μ hμ ξ G Gμ hm hn]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div,norm_mul]
  have hnm : ‖(μ:ℂ)‖=μ := by simp [Complex.norm_real,abs_of_pos hμ]
  have hn2 : ‖(2:ℂ)‖=2 := by norm_num
  rw [hnm,hn2]
  apply add_le_add
  · have hh : ‖G-Gμ‖/(‖ξ-(μ:ℂ)‖*‖ξ+(μ:ℂ)‖) ≤ C*L/‖ξ+(μ:ℂ)‖ := by
      apply (div_le_div_iff₀ (mul_pos hδ hp) hp).mpr
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hmod)]
    refine hh.trans ?_
    apply (div_le_div_iff₀ hp (by positivity : 0<3*μ)).mpr
    nlinarith [mul_nonneg (mul_nonneg hC hL) (sub_nonneg.mpr hb)]
  · apply (div_le_div_iff₀ (by positivity : 0<2*μ*‖ξ+(μ:ℂ)‖) (by positivity : 0<3*μ^2)).mpr
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg Gμ) hμ.le) (sub_nonneg.mpr hb)]

end KGActual

#print axioms KGActual.simplex_first_resonance_partition
#print axioms KGActual.simplex_interior_arguments
#print axioms KGActual.simplex_small_other_arguments
#print axioms KGActual.first_resonance_pole_identity
#print axioms KGActual.first_resonance_pole_remainder
