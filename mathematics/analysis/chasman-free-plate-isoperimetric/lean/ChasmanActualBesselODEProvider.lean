import ChasmanActualEntireBesselProvider

namespace ChasmanFreePlate
noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option maxHeartbeats 2500000

/-- Coefficient-order shift of the entire normalized series. -/
theorem actual_bessel_shift_coeff {β:ℝ} (hβ:0≤β) (z:ℝ) (n:ℕ):
    ((n:ℝ)+1)*actualBesselTerm β z (n+1)=
      z/(4*(β+1))*actualBesselTerm (β+1) z n:=by
  induction n with
  | zero=>
    simp [actualBesselTerm]
  | succ n ih=>
    have hN:0<(n:ℝ)+1:=by positivity
    have h2:0<(n:ℝ)+2:=by positivity
    have hb:0<β+1:=by linarith
    have hNβ:0<(n:ℝ)+β+2:=by positivity
    have ih':actualBesselTerm β z (n+1)=
        (z/(4*(β+1))*actualBesselTerm (β+1) z n)/((n:ℝ)+1):=by
      apply (eq_div_iff hN.ne').2
      linarith only [ih]
    rw [show actualBesselTerm β z (n+1+1)=actualBesselTerm β z (n+1)*z/(4*((↑(n+1):ℝ)+1)*((↑(n+1):ℝ)+β+1)) from rfl,
      show actualBesselTerm (β+1) z (n+1)=actualBesselTerm (β+1) z n*z/(4*((n:ℝ)+1)*((n:ℝ)+(β+1)+1)) from rfl,ih']
    push_cast
    field_simp [hN.ne',h2.ne',hb.ne',hNβ.ne']
    <;> ring

theorem actual_bessel_consecutive_coeff {β:ℝ} (hβ:0≤β) (z:ℝ) (n:ℕ):
    actualBesselTerm (β+1) z n=(β+1)/(β+(n:ℝ)+1)*actualBesselTerm β z n:=by
  induction n with
  | zero=>simp [actualBesselTerm,show β+1≠0 by linarith]
  | succ n ih=>
    rw [show actualBesselTerm (β+1) z (n+1)=actualBesselTerm (β+1) z n*z/(4*((n:ℝ)+1)*((n:ℝ)+(β+1)+1)) from rfl,
      show actualBesselTerm β z (n+1)=actualBesselTerm β z n*z/(4*((n:ℝ)+1)*((n:ℝ)+β+1)) from rfl,ih]
    push_cast
    have hn:0<(n:ℝ)+1:=by positivity
    have hb:0<β+(n:ℝ)+1:=by positivity
    have hb':0<β+(n:ℝ)+2:=by positivity
    field_simp [hn.ne',hb.ne',hb'.ne']
    <;> ring

theorem actual_bessel_consecutive_diff {β:ℝ} (hβ:0≤β) (z:ℝ) (n:ℕ):
    actualBesselTerm β z (n+1)-actualBesselTerm (β+1) z (n+1)=
       z/(4*(β+1)*(β+2))*actualBesselTerm (β+2) z n:=by
  have hN:0<(n:ℝ)+1:=by positivity
  have hb:0<β+1:=by linarith
  have hb':0<β+2:=by linarith
  have hNβ:0<β+(n:ℝ)+2:=by positivity
  have hS:=actual_bessel_shift_coeff hβ z n
  have he:actualBesselTerm β z (n+1)=
      (z/(4*(β+1))*actualBesselTerm (β+1) z n)/((n:ℝ)+1):=by
    apply (eq_div_iff hN.ne').2
    linarith only [hS]
  have hT:=actual_bessel_consecutive_coeff (by linarith : 0≤β+1) z n
  rw [show β+1+1=β+2 by ring] at hT
  rw [actual_bessel_consecutive_coeff hβ z (n+1),he,hT]
  push_cast
  field_simp [hN.ne',hb.ne',hb'.ne',hNβ.ne']
  <;> ring

theorem actual_mode_value_series (β z C r:ℝ):
    actualBesselMode β z C r=C*r*(∑' n,actualBesselTerm β (z*r^2) n):=by
  unfold actualBesselMode
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_comm z (r^2),actual_bessel_term_scaling,←pow_mul]
  unfold actualBesselModeTerm
  rw [pow_succ]
  ring

theorem actual_mode_d_series (β z C r:ℝ):
    actualBesselModeD β z C r=C*(∑' n:ℕ,(2*(n:ℝ)+1)*actualBesselTerm β (z*r^2) n):=by
  unfold actualBesselModeD
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_comm z (r^2),actual_bessel_term_scaling,←pow_mul]
  unfold actualBesselModeDTerm
  ring

theorem actual_bessel_term_neg (β z:ℝ) (n:ℕ):
    actualBesselTerm β (-z) n=(-1:ℝ)^n*actualBesselTerm β z n:=by
  simpa using actual_bessel_term_scaling β z (-1) n

theorem actual_mode_zero (β z C:ℝ):actualBesselMode β z C 0=0:=by
  rw [actual_mode_value_series]
  simp

theorem actual_mode_d_zero (β z C:ℝ):actualBesselModeD β z C 0=C:=by
  rw [actual_mode_d_series]
  have E:(∑' n:ℕ,(2*(n:ℝ)+1)*actualBesselTerm β (z*0^2) n)=1:=by
    rw [tsum_eq_single 0]
    · simp [actualBesselTerm]
    · intro n hn
      cases n with
      | zero=>contradiction
      | succ n=>simp [actualBesselTerm]
  rw [E,mul_one]

/-- q term is the exact difference quotient of the nth terms.
Its first nonzero term has a regular odd radial power. -/
def actualModeQTerm (β z C:ℝ) (n:ℕ) (r:ℝ):ℝ :=
  (C*actualBesselTerm β z n*r^(2*n)-actualBesselModeDTerm β z C n r)/r

private theorem actual_mode_B_summable {β:ℝ} (hβ:0≤β) (z C r:ℝ):
    Summable (fun n=>C*actualBesselTerm β z n*r^(2*n)):=by
  have H:Summable (fun n=>C*actualBesselTerm β ((r^2)*z) n):=
    (actual_bessel_term_entire_summable hβ _).mul_left _
  simp_rw [actual_bessel_term_scaling,←pow_mul] at H
  exact H.congr (fun n=>by ring)

theorem actual_mode_qTerm_summable {β:ℝ} (hβ:0≤β) (z C r:ℝ):
    Summable (fun n=>actualModeQTerm β z C n r):=by
  have H:Summable (fun n=>C*actualBesselTerm β z n*r^(2*n)-actualBesselModeDTerm β z C n r):=
    (actual_mode_B_summable hβ z C r).sub (actual_mode_summable hβ z C r).2.1
  simpa [actualModeQTerm,div_eq_mul_inv] using H.mul_right r⁻¹

theorem actual_mode_qTerm_tsum {β:ℝ} (hβ:0≤β) (z C:ℝ) {r:ℝ} (hr:r≠0):
    radialQ (actualBesselMode β z C) (actualBesselModeD β z C) r=
      ∑' n,actualModeQTerm β z C n r:=by
  have hB:radialB (actualBesselMode β z C) r=
      ∑' n,C*actualBesselTerm β z n*r^(2*n):=by
    unfold radialB actualBesselMode
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    unfold actualBesselModeTerm
    rw [pow_succ]
    field_simp [hr]
  unfold radialQ
  rw [hB,actualBesselModeD,← (actual_mode_B_summable hβ z C r).tsum_sub
    (actual_mode_summable hβ z C r).2.1,← tsum_div_const]
  rfl

/-- The exact q recurrence generates the adjacent Bessel order. -/
theorem actual_mode_q_identity {β:ℝ} (hβ:0≤β) (z C r:ℝ):
    radialQ (actualBesselMode β z C) (actualBesselModeD β z C) r =
      -(z/(2*(β+1)))*actualBesselMode (β+1) z C r:=by
  by_cases hr:r=0
  · subst r
    simp [radialQ,actual_mode_zero]
  · rw [actual_mode_qTerm_tsum hβ z C hr,(actual_mode_qTerm_summable hβ z C r).tsum_eq_zero_add]
    have h0:actualModeQTerm β z C 0 r=0:=by simp [actualModeQTerm,actualBesselModeDTerm,actualBesselTerm]
    rw [h0,zero_add,actualBesselMode,←tsum_mul_left]
    apply tsum_congr
    intro n
    have hN:0<(n:ℝ)+1:=by positivity
    have hb:0<β+1:=by linarith
    have H:=actual_bessel_shift_coeff hβ z n
    have he:actualBesselTerm β z (n+1)=
        (z/(4*(β+1))*actualBesselTerm (β+1) z n)/((n:ℝ)+1):=by
      apply (eq_div_iff hN.ne').2;linarith only [H]
    unfold actualModeQTerm actualBesselModeDTerm actualBesselModeTerm
    rw [he,show 2*(n+1)=2*n+1+1 by omega,pow_succ]
    push_cast
    field_simp [hr,hN.ne',hb.ne']
    <;> ring

/-- The actual degree-one radial ODE for the entire series, including
the singular coefficient expressed as its regular q field. -/
theorem actual_mode_ODE {β:ℝ} (hβ:0≤β) (z C:ℝ) {r:ℝ} (hr:r≠0):
    actualBesselModeDD β z C r=
      (2*β-1)*radialQ (actualBesselMode β z C) (actualBesselModeD β z C) r+
      z*actualBesselMode β z C r:=by
  apply sub_eq_iff_eq_add'.mp
  rw [actualBesselModeDD,actual_mode_qTerm_tsum hβ z C hr,←tsum_mul_left,
    ← (actual_mode_summable hβ z C r).2.2.tsum_sub ((actual_mode_qTerm_summable hβ z C r).mul_left (2*β-1))]
  have hS:Summable (fun n=>actualBesselModeDDTerm β z C n r-(2*β-1)*actualModeQTerm β z C n r):=
    (actual_mode_summable hβ z C r).2.2.sub ((actual_mode_qTerm_summable hβ z C r).mul_left _)
  rw [hS.tsum_eq_zero_add]
  have h0:actualBesselModeDDTerm β z C 0 r-(2*β-1)*actualModeQTerm β z C 0 r=0:=by
    simp [actualModeQTerm,actualBesselModeDTerm,actualBesselModeDDTerm,actualBesselTerm]
  rw [h0,zero_add,actualBesselMode,←tsum_mul_left]
  apply tsum_congr
  intro n
  have hN:0<(n:ℝ)+1:=by positivity
  have hNβ:0<(n:ℝ)+β+1:=by positivity
  unfold actualBesselModeDDTerm actualModeQTerm actualBesselModeDTerm actualBesselModeTerm
  rw [show actualBesselTerm β z (n+1)=actualBesselTerm β z n*z/(4*((n:ℝ)+1)*((n:ℝ)+β+1)) from rfl,
    show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1)=2*n+1+1 by omega,pow_succ]
  push_cast
  field_simp [hr,hN.ne',hNβ.ne']
  <;> ring

#print axioms actual_bessel_consecutive_diff
#print axioms actual_mode_q_identity
#print axioms actual_mode_ODE
end
end ChasmanFreePlate
