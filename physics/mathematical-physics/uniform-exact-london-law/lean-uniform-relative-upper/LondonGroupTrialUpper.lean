import LondonBoundedPartition

open MeasureTheory Set Filter Finset Metric
open scoped BigOperators Topology InnerProductSpace
namespace LondonUniform
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type*} [DecidableEq I]

theorem parity_excitation_norm_squared
    (P : I → H ≃ₗᵢ[ℝ] H) (s : Finset (Finset I))
    (ψ : Finset I → H) (a : Finset I → ℝ)
    (hψ : ∀ e ∈ s,parityVec e P (ψ e)) :
    ‖(∑ e∈s,a e • ψ e)‖^2 = ∑ e∈s,a e^2*‖ψ e‖^2 := by
  let M : Form H := innerₗ H
  have hM : ∀ i x y,M (P i x) (P i y)=M x y := fun i x y => (P i).inner_map_map x y
  have ho : ∀ e∈s,∀ f∈s,e≠f → M (ψ e) (ψ f)=0 :=
    fun e he f hf hef => parity_forces_offdiag_zero P M hM e f hef (hψ e he) (hψ f hf)
  rw [← real_inner_self_eq_norm_sq]
  change M (∑ e∈s,a e • ψ e) (∑ e∈s,a e • ψ e) = _
  rw [diagonal_summed_form s ψ a M ho]
  apply sum_congr rfl
  intro e _
  rw [show M (ψ e) (ψ e)=‖ψ e‖^2 from real_inner_self_eq_norm_sq _]

theorem physical_group_upper_calibrated {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ev : H →ₗ[ℝ] (X→ℝ)) (coord : X→I→E3)
    (P : I → H ≃ₗᵢ[ℝ] H) (s : Finset (Finset I)) (left right : Finset I → I)
    (r : Finset I → ℝ) (dir : Finset I→E3) (R : ℝ) (hR : 0<R)
    (Φ : H) (ψ : Finset I→H) (A : Form H) (V : Finset I→Form H)
    (hSet : ∀ e∈s,e.card=2) (hr : ∀ e∈s,R≤r e) (hDir : ∀ e∈s,‖dir e‖=1)
    (hΦ : parityVec ∅ P Φ) (hψ : ∀ e∈s,parityVec e P (ψ e)) (hΦN : ‖Φ‖=1)
    (hA : ∀ x y,A x y=A y x) (hV : ∀ e∈s,∀ x y,V e x y=V e y x)
    (hA0 : A Φ Φ=0)
    (hAinv : ∀ i x y,A (P i x) (P i y)=A x y)
    (hVinv : ∀ e i,i∉e → ∀ x y,V e (P i x) (P i y)=V e x y)
    (hNewton : ∀ e∈s,V e Φ Φ=0)
    (C ε α β J : ℝ) (hC : 0≤C) (hε : 0≤ε) (hα : 0≤α) (hβ : 0≤β) (hJ : 0≤J)
    (cost dipole : Finset I→ℝ)
    (hCost : ∀ e∈s,A (ψ e) (ψ e)≤cost e+α)
    (hDipole : ∀ e∈s, ((r e)^3)⁻¹*(dipole e-β) ≤ V e Φ (ψ e))
    (hCal : ∀ e∈s,C-ε ≤ 2*dipole e-cost e)
    (hJ' : ∀ e∈s,‖ψ e‖^2≤J)
    (a : Finset I→ℝ := fun e=>((r e)^3)⁻¹)
    (ha : ∀ e,a e=((r e)^3)⁻¹ := by intro; rfl)
    (Ξ : H := ∑ e∈s,a e • ψ e)
    (hΞ : Ξ=∑ e∈s,a e • ψ e := by rfl)
    (hEvI : Integrable (fun z=> (ev Ξ z)^2) μ)
    (hEvN : (∫ z,(ev Ξ z)^2 ∂μ)=‖Ξ‖^2)
    (hSupports : ∀ e∈s,∀ᵐ z ∂μ, ev Ξ z ≠ 0 →
      ‖coord z (left e)‖≤r e/10 ∧ ‖coord z (right e)‖≤r e/10)
    (hQuadRaw : ∀ e∈s,V e Ξ Ξ =
      ∫ z, neutralPairPotential (r e) (dir e) (coord z (left e)) (coord z (right e))*(ev Ξ z)^2 ∂μ)
    (hQuadI : ∀ e∈s,Integrable (fun z=>
      neutralPairPotential (r e) (dir e) (coord z (left e)) (coord z (right e))*(ev Ξ z)^2) μ) :
    let b := ‖Ξ‖^2
    let W := ∑ e∈s,((r e)^6)⁻¹
    let Ψ := (Real.sqrt (1+b))⁻¹ • (Φ-Ξ)
    ‖Ψ‖=1 ∧ (A+∑ e∈s,V e) Ψ Ψ ≤
      -(C-ε-α-2*β-5*(s.card:ℝ)*J/R-C*J*(s.card:ℝ)/R^6)*W := by
  let W₀ := ∑ e∈s,(a e)^2
  let W := ∑ e∈s,((r e)^6)⁻¹
  let b := ‖Ξ‖^2
  have hW : W₀=W := by
    apply sum_congr rfl
    intro e _
    rw [ha,inv_pow, ← pow_mul]
  have heN : ∀ e∈s,e≠∅ := by intro e he h; have := hSet e he; simpa [h] using this
  have hv : ‖Φ-Ξ‖^2=1+b := by
    rw [hΞ]
    rw [parity_trial_norm_squared P s ψ a Φ hΦ hψ heN hΦN,
      ← parity_excitation_norm_squared P s ψ a hψ,← hΞ]
  have hb : b ≤ J*W₀ := by
    unfold b
    rw [hΞ,parity_excitation_norm_squared P s ψ a hψ,mul_sum]
    exact sum_le_sum (fun e he => by
      rw [mul_comm J]
      exact mul_le_mul_of_nonneg_left (hJ' e he) (sq_nonneg _))
  have hWb : W₀ ≤ (s.card:ℝ)/R^6 := by
    rw [hW]
    calc
      _ ≤ ∑ _e∈s,(R^6)⁻¹ := by
        apply sum_le_sum
        intro e he
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hR.le (hr e he) _)
      _ = _ := by simp [div_eq_mul_inv]
  have hb' : b≤J*(s.card:ℝ)/R^6 := by
    calc b≤J*W₀ := hb
         _ ≤ J*((s.card:ℝ)/R^6) := mul_le_mul_of_nonneg_left hWb hJ
         _ = _ := by ring
  have hVQ e (he : e∈s) : V e Ξ Ξ ≤ (5/R)*b := by
    change V e Ξ Ξ ≤ (5/R)*‖Ξ‖^2
    rw [hQuadRaw e he,← hEvN,← integral_const_mul]
    apply integral_mono_ae (hQuadI e he) (hEvI.const_mul _)
    filter_upwards [hSupports e he] with z hz
    by_cases hz' : ev Ξ z = 0
    · simp [hz']
    have hK := actual_neutral_pair_uniform_bound _ _ _ _ (hR.trans_le (hr e he)) (hDir e he)
      (hz hz').1 (hz hz').2
    have hK' := (le_abs_self _).trans (hK.trans (div_le_div_of_nonneg_left (by norm_num) hR (hr e he)))
    exact mul_le_mul_of_nonneg_right hK' (sq_nonneg _)
  have hQT : (∑ e∈s,V e) Ξ Ξ ≤ (5*(s.card:ℝ)*J/R)*W₀ := by
    simp only [LinearMap.sum_apply]
    calc
      _ ≤ ∑ _e∈s,(5/R)*b := sum_le_sum hVQ
      _ = (5*(s.card:ℝ)/R)*b := by simp; ring
      _ ≤ (5*(s.card:ℝ)/R)*(J*W₀) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hAZ e (he : e∈s) : A Φ (ψ e)=0 :=
    parity_forces_offdiag_zero P A hAinv ∅ e (heN e he).symm hΦ (hψ e he)
  have hAO e (he : e∈s) f (hf : f∈s) (hef : e≠f) : A (ψ e) (ψ f)=0 :=
    parity_forces_offdiag_zero P A hAinv e f hef (hψ e he) (hψ f hf)
  have hVS e (he : e∈s) f (hf : f∈s) (hef : e≠f) : V e Φ (ψ f)=0 :=
    parity_pair_interaction_select P V hVinv e f (hSet e he) (hSet f hf) hef hΦ (hψ f hf)
  have hPair (e) (he : e∈s) :
      a e^2*A (ψ e) (ψ e)-2*a e*V e Φ (ψ e)≤-(C-(ε+α+2*β))*a e^2 := by
    have h := matched_local_pair_calibration (β := β) (V := V e Φ (ψ e)) (hR.trans_le (hr e he)) (ha e)
      (hCal e he) (hCost e he) (by simpa only [ha] using hDipole e he)
    convert h using 1 <;> ring
  have hForm := group_form_correlated_upper s ψ a A V Φ hA hV hA0 hNewton hAZ hAO hVS
    C (ε+α+2*β) (5*(s.card:ℝ)*J/R) hC (by positivity) (by positivity) hPair Ξ hΞ W₀ rfl hQT
  have hNorm := normalization_retains_relative_group_gain (A+∑ e∈s,V e) (Φ-Ξ)
    hC (show 0≤ε+α+2*β+5*(s.card:ℝ)*J/R by positivity) (show 0≤W₀ from sum_nonneg fun _ _ => sq_nonneg _)
    (show (A+∑ e∈s,V e) (Φ-Ξ) (Φ-Ξ)≤-(C-(ε+α+2*β+5*(s.card:ℝ)*J/R))*W₀ by
      convert hForm using 1 <;> ring) b (sq_nonneg _) hv
  refine ⟨hNorm.1,hNorm.2.trans ?_⟩
  rw [hW]
  have hbn : C*b≤C*J*(s.card:ℝ)/R^6 := by
    convert mul_le_mul_of_nonneg_left hb' hC using 1 <;> ring
  exact mul_le_mul_of_nonneg_right (by linarith)
    (show 0≤W from sum_nonneg fun e he => inv_nonneg.2 (pow_nonneg (hR.le.trans (hr e he)) _))

#print axioms physical_group_upper_calibrated
end
end LondonUniform
