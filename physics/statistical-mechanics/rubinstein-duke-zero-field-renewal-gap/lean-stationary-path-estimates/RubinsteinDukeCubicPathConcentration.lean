import RubinsteinDukeActualObservableBounds

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdBadConfiguration (n : ℕ) (d ε : ℝ) (S : Finset (Fin (n+1))) : Prop :=
  let ρ := occDensity d
  let R := (n:ℝ)+2/(2*d+1)
  let N := (n:ℝ)+1
  ε ≤ |rdParticleNumber S-ρ*N|/N ∨
  ε ≤ |rdActualHeight n d S-rdExpectation ρ (rdActualHeight n d)|/N ∨
  ε ≤ |R*rdBracketDensity n d S-2*ρ*(1-ρ)|

noncomputable instance rdBadConfigurationDecidable (n : ℕ) (d ε : ℝ) : DecidablePred (rdBadConfiguration n d ε) := Classical.decPred _

noncomputable def rdConcentrationParameter (ε : ℝ) : ℝ := min (1/4) (ε/64)

theorem rdConcentrationParameter_pos (ε : ℝ) (hε : 0 < ε) :
    0 < rdConcentrationParameter ε := lt_min (by norm_num) (by positivity)

theorem rd_one_time_actual_concentration (n : ℕ) (hn : 1 ≤ n) (d ε : ℝ)
    (hd : 0 ≤ d) (hε : 0 < ε) :
    rdExpectation (occDensity d) (fun S => if rdBadConfiguration n d ε S then 1 else 0) ≤
      6*Real.exp (-(rdConcentrationParameter ε*ε/4)*((n:ℝ)+1)) := by
  classical
  let ρ := occDensity d
  let R := (n:ℝ)+2/(2*d+1)
  let N := (n:ℝ)+1
  let t := rdConcentrationParameter ε
  let u := ε*N/2
  let F₀ := rdParticleNumber (n:=n)
  let F₁ := rdActualHeight n d
  let F₂ := rdRawBracket n d
  have hρ := rdOccDensity_interval d hd
  have ht : 0 < t := rdConcentrationParameter_pos ε hε
  have ht4 : t*4 ≤ 1 := by
    have h := min_le_left (1/4:ℝ) (ε/64)
    change t ≤ 1/4 at h
    linarith
  have ht64 : t ≤ ε/64 := min_le_right _ _
  have hN : 0 < N := by unfold N; positivity
  have hεN : 0 ≤ ε*N := mul_nonneg hε.le hN.le
  have hR : 0 < R := by unfold R; positivity
  have hRlarge : N/2 ≤ R := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hκ : 0 ≤ 2/(2*d+1) := by positivity
    unfold N R
    linarith
  have hexp : N*t^2*4^2-t*u ≤ -(t*ε/4)*N := by
    unfold u
    have h : 16*t^2 ≤ t*ε/4 := by
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht64)]
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr h)]
  have hF₀ (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
      |F₀ (insert i S)-F₀ S| ≤ 4 :=
    (rdParticleNumber_bounded_difference n i S).trans (by norm_num)
  have hF₁ (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
      |F₁ (insert i S)-F₁ S| ≤ 4 :=
    (rdActualHeight_bounded_difference n d hd i S).trans (by norm_num)
  have hF₂ (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
      |F₂ (insert i S)-F₂ S| ≤ 4 := rdRawBracket_bounded_difference n d hd i S
  have htail (F : Finset (Fin (n+1)) → ℝ)
      (hF : ∀ i S, |F (insert i S)-F S| ≤ 4) :
      rdExpectation ρ (fun S => if u ≤ |F S-rdExpectation ρ F| then 1 else 0) ≤
        2*Real.exp (-(t*ε/4)*N) := by
    have hh := rd_product_bounded_difference_tail ρ hρ.1 hρ.2 4 t u (by norm_num) ht.le ht4 F hF
    simp only [Fintype.card_fin,Nat.cast_succ] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))
  have hpoint (S : Finset (Fin (n+1))) :
      (if rdBadConfiguration n d ε S then (1:ℝ) else 0) ≤
      (if u ≤ |F₀ S-rdExpectation ρ F₀| then 1 else 0) +
      (if u ≤ |F₁ S-rdExpectation ρ F₁| then 1 else 0) +
      (if u ≤ |F₂ S-rdExpectation ρ F₂| then 1 else 0) := by
    have hm₀ : rdExpectation ρ F₀ = ρ*N := rdParticleNumber_mean n ρ
    have hm₂ : rdExpectation ρ F₂ = 2*ρ*(1-ρ)*R := rdRawBracket_mean n d hd
    have hid : R*rdBracketDensity n d S-2*ρ*(1-ρ) =
        (F₂ S-rdExpectation ρ F₂)/R := by
      rw [hm₂,rdRawBracket_matches]
      change R*(F₂ S/R^2)-2*ρ*(1-ρ) = (F₂ S-2*ρ*(1-ρ)*R)/R
      field_simp
    by_cases hb : rdBadConfiguration n d ε S
    · rw [if_pos hb]
      change ε ≤ |F₀ S-ρ*N|/N ∨ ε ≤ |F₁ S-rdExpectation ρ F₁|/N ∨ _ at hb
      rcases hb with h0|h1|h2
      · have h := (le_div_iff₀ hN).mp h0
        have hh : u ≤ |F₀ S-rdExpectation ρ F₀| := by rw [hm₀];unfold u;linarith
        rw [if_pos hh]
        split_ifs <;> norm_num
      · have h := (le_div_iff₀ hN).mp h1
        have hh : u ≤ |F₁ S-rdExpectation ρ F₁| := by unfold u;linarith
        rw [if_pos hh]
        split_ifs <;> norm_num
      · change ε ≤ |R*rdBracketDensity n d S-2*ρ*(1-ρ)| at h2
        rw [hid,abs_div,abs_of_pos hR] at h2
        have h := (le_div_iff₀ hR).mp h2
        have hh : u ≤ |F₂ S-rdExpectation ρ F₂| := by
          unfold u
          nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hRlarge)]
        rw [if_pos hh]
        split_ifs <;> norm_num
    · rw [if_neg hb]
      split_ifs <;> norm_num
  have hh := rdExpectation_mono ρ hρ.1 hρ.2 _ _ hpoint
  have hh' := add_le_add (add_le_add (htail F₀ hF₀) (htail F₁ hF₁)) (htail F₂ hF₂)
  have he : rdExpectation ρ (fun S =>
      (if u ≤ |F₀ S-rdExpectation ρ F₀| then 1 else 0) +
      (if u ≤ |F₁ S-rdExpectation ρ F₁| then 1 else 0) +
      (if u ≤ |F₂ S-rdExpectation ρ F₂| then 1 else 0)) =
      rdExpectation ρ (fun S => if u ≤ |F₀ S-rdExpectation ρ F₀| then 1 else 0) +
      rdExpectation ρ (fun S => if u ≤ |F₁ S-rdExpectation ρ F₁| then 1 else 0) +
      rdExpectation ρ (fun S => if u ≤ |F₂ S-rdExpectation ρ F₂| then 1 else 0) := by
    rw [← map_add,← map_add]
    rfl
  rw [he] at hh
  change rdExpectation ρ (fun S => if rdBadConfiguration n d ε S then 1 else 0) ≤ 6*Real.exp (-(t*ε/4)*N)
  exact hh.trans (hh'.trans (by ring_nf; exact le_rfl))

/-- Uniform failure-probability bound for the three physical observables appearing in
the cubic-scale path concentration statement, under the stationary actual attempt
chain with independent Poisson count of parameter Λ times the horizon. -/
theorem rd_actual_time_concentration (n : ℕ) (hn : 1 ≤ n) (d ε T : ℝ)
    (hd : 0 ≤ d) (hε : 0 < ε) (hT : 0 ≤ T) :
    rdPoissonHit n d (rdAttemptTotalRate n d*(((n:ℝ)+1)^3*T)) (rdBadConfiguration n d ε) ≤
      (1+rdAttemptTotalRate n d*(((n:ℝ)+1)^3*T))*6*
      Real.exp (-(rdConcentrationParameter ε*ε/4)*((n:ℝ)+1)) := by
  classical
  have ht : 0 ≤ (((n:ℝ)+1)^3*T) := by positivity
  have h := rd_stationary_time_hit_bound n d (((n:ℝ)+1)^3*T) hd ht (rdBadConfiguration n d ε)
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left
  · exact rd_one_time_actual_concentration n hn d ε hd hε
  · have hpos := rdAttemptTotalRate_pos n d hd
    positivity

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_one_time_actual_concentration
#print axioms RubinsteinDuke.rd_actual_time_concentration
