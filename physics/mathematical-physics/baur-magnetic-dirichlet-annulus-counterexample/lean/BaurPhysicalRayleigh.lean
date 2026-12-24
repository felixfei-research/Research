import BaurPhysicalLogTrial
open MeasureTheory Set Real Filter intervalIntegral
noncomputable section
namespace BaurAnnulus

theorem physical_trial_product_derivative (eta deta : ℝ→ℝ) (x : ℝ)
    (he : HasDerivAt eta (deta x) x) :
    HasDerivAt (fun z=>h z*eta z) (hprime*eta x+h x*deta x) x :=
  (physical_h_derivative x).mul he

theorem physical_trial_norm_lower (m : ℕ) (eta : ℝ→ℝ) (q : ℝ)
    (hq : 0≤q) (he : ∀ x∈Icc (1:ℝ) 2,q≤eta x)
    (hc : ContinuousOn eta (Icc a b)) :
    q^2/81 ≤ ∫ x in Icc a b, nDensity m eta x := by
  have hi : IntegrableOn (nDensity m eta) (Icc a b) :=
    ((w_continuous m).continuousOn.mul ((h_continuous.continuousOn.mul hc).pow 2)).integrableOn_Icc
  have hmid : IntegrableOn (nDensity m eta) (Icc (1:ℝ) 2) := hi.mono_set middle_subset
  have hconst : IntegrableOn (fun _ : ℝ => q^2/81) (Icc (1:ℝ) 2) :=
    continuousOn_const.integrableOn_Icc
  have hl : (∫ x in Icc (1:ℝ) 2,q^2/81) ≤ ∫ x in Icc (1:ℝ) 2,nDensity m eta x := by
    apply setIntegral_mono_on hconst hmid measurableSet_Icc
    intro x hx
    have hx0 : 0≤x := by linarith [hx.1]
    have hw : 1/9≤w m x := by
      unfold w
      calc
        _ = 1*(1/9) := by ring
        _ ≤ _ := mul_le_mul (one_le_pow₀ hx.1) (exp_middle hx) (by norm_num) (pow_nonneg hx0 _)
    have hh : 1/3≤h x := h_middle hx
    have he' := he x hx
    have hη : 0≤eta x := hq.trans he'
    have hp : q/3 ≤ h x*eta x := by
      have h := mul_le_mul hh he' hq (by linarith : 0≤h x)
      simpa [div_eq_mul_inv,mul_comm,mul_assoc] using h
    have hs : (q/3)^2 ≤ (h x*eta x)^2 := pow_le_pow_left₀ (by positivity) hp _
    unfold nDensity
    calc
      _ = (1/9)*(q/3)^2 := by ring
      _ ≤ _ := mul_le_mul hw hs (sq_nonneg _) (by linarith)
  have hun : (∫ x in Icc (1:ℝ) 2,nDensity m eta x) ≤ ∫ x in Icc a b,nDensity m eta x := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      unfold nDensity w
      exact mul_nonneg (mul_nonneg (pow_nonneg (a_pos.le.trans hx.1) _) (Real.exp_nonneg _)) (sq_nonneg _)
    · exact Filter.Eventually.of_forall middle_subset
  have hval : (∫ _x in Icc (1:ℝ) 2,q^2/81)=q^2/81 := by
    rw [setIntegral_const,Measure.real,Real.volume_Icc]
    norm_num [smul_eq_mul]
  rw [hval] at hl
  exact hl.trans hun

/-- All three actual Q and N integrals give Rayleigh quotients below 3B.
The piecewise derivative of the logarithmic cutoff is represented by the
sum over the two adjacent intervals. -/
theorem actual_three_annular_rayleigh_below_disk (B : ℝ) (hB : 0<B) :
    B+2*B*((∫ x in a..1, qDensity 0 logEta logD x)+
      (∫ x in 1..b, qDensity 0 (fun _=>1) (fun _=>0) x))/
      (∫ x in Icc a b,nDensity 0 eta0 x)<3*B ∧
    B+2*B*(∫ x in Icc a b,qDensity 1 etaTail tailD x)/
      (∫ x in Icc a b,nDensity 1 etaTail x)<3*B ∧
    B+2*B*(∫ x in Icc a b,qDensity 2 etaTail tailD x)/
      (∫ x in Icc a b,nDensity 2 etaTail x)<3*B := by
  have h0 := physical_trial_norm_lower 0 eta0 1 (by norm_num)
    (fun x hx=>by rw [eta0_middle hx]) (eta0_continuousOn a_pos)
  have h1 := physical_trial_norm_lower 1 etaTail (1/2) (by norm_num)
    (fun x hx=>etaTail_middle hx) (etaTail_continuousOn a_pos)
  have h2 := physical_trial_norm_lower 2 etaTail (1/2) (by norm_num)
    (fun x hx=>etaTail_middle hx) (etaTail_continuousOn a_pos)
  have hn := physical_log_trial_negative
  have ht := physical_tail_trial_1_2_negative
  constructor
  · have hp : (0:ℝ)<(∫ x in Icc a b,nDensity 0 eta0 x) := by linarith
    have hq : (∫ x in a..1, qDensity 0 logEta logD x)+(∫ x in 1..b, qDensity 0 (fun _=>1) (fun _=>0) x) < (∫ x in Icc a b,nDensity 0 eta0 x) := by linarith
    have hf := (div_lt_iff₀ hp).2 (show 2*B*((∫ x in a..1,qDensity 0 logEta logD x)+(∫ x in 1..b,qDensity 0 (fun _=>1) (fun _=>0) x))<2*B*(∫ x in Icc a b,nDensity 0 eta0 x) from mul_lt_mul_of_pos_left hq (by positivity))
    linarith
  · constructor
    · have hp : (0:ℝ)<(∫ x in Icc a b,nDensity 1 etaTail x) := by linarith
      have hq : (∫ x in Icc a b,qDensity 1 etaTail tailD x) < (∫ x in Icc a b,nDensity 1 etaTail x) := by linarith [ht.1]
      have hf := (div_lt_iff₀ hp).2 (show 2*B*(∫ x in Icc a b,qDensity 1 etaTail tailD x)<2*B*(∫ x in Icc a b,nDensity 1 etaTail x) from mul_lt_mul_of_pos_left hq (by positivity))
      linarith
    · have hp : (0:ℝ)<(∫ x in Icc a b,nDensity 2 etaTail x) := by linarith
      have hq : (∫ x in Icc a b,qDensity 2 etaTail tailD x) < (∫ x in Icc a b,nDensity 2 etaTail x) := by linarith [ht.2]
      have hf := (div_lt_iff₀ hp).2 (show 2*B*(∫ x in Icc a b,qDensity 2 etaTail tailD x)<2*B*(∫ x in Icc a b,nDensity 2 etaTail x) from mul_lt_mul_of_pos_left hq (by positivity))
      linarith

#print axioms BaurAnnulus.physical_trial_product_derivative
#print axioms BaurAnnulus.physical_trial_norm_lower
#print axioms BaurAnnulus.actual_three_annular_rayleigh_below_disk
end BaurAnnulus
