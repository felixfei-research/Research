import ChasmanActualBesselODEProvider

namespace ChasmanFreePlate
noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option maxHeartbeats 2900000

theorem actual_mode_moment_term_shift (d:ℕ) (z C c:ℝ) (n:ℕ):
    actualBesselModeDDTerm ((d:ℝ)/2) z C (n+1) 1-
      c*actualModeQTerm ((d:ℝ)/2) z C (n+1) 1 =
      C*actualBoundaryTerm d z c n:=by
  unfold actualBesselModeDDTerm actualModeQTerm actualBesselModeDTerm actualBoundaryTerm
  simp only [one_pow,mul_one,div_one]
  push_cast
  ring

theorem actual_boundary_term_entire_summable (d:ℕ) (z c:ℝ):
    Summable (actualBoundaryTerm d z c):=by
  have hβ:0≤(d:ℝ)/2:=by positivity
  have H:Summable (fun n=>actualBesselModeDDTerm ((d:ℝ)/2) z 1 n 1-
      c*actualModeQTerm ((d:ℝ)/2) z 1 n 1):=
    (actual_mode_summable hβ z 1 1).2.2.sub ((actual_mode_qTerm_summable hβ z 1 1).mul_left c)
  have H':Summable (fun n:ℕ=>actualBesselModeDDTerm ((d:ℝ)/2) z 1 (n+1) 1-
      c*actualModeQTerm ((d:ℝ)/2) z 1 (n+1) 1):=
    H.comp_injective (by intro i j he; change i+1=j+1 at he;omega)
  exact H'.congr (fun n=>by simpa using actual_mode_moment_term_shift d z 1 c n)

theorem actual_mode_boundary_moment (d:ℕ) (z C c:ℝ):
    actualBesselModeDD ((d:ℝ)/2) z C 1-
    c*radialQ (actualBesselMode ((d:ℝ)/2) z C) (actualBesselModeD ((d:ℝ)/2) z C) 1=
      C*(∑' n,actualBoundaryTerm d z c n):=by
  have hβ:0≤(d:ℝ)/2:=by positivity
  have H:Summable (fun n=>actualBesselModeDDTerm ((d:ℝ)/2) z C n 1-
      c*actualModeQTerm ((d:ℝ)/2) z C n 1):=
    (actual_mode_summable hβ z C 1).2.2.sub ((actual_mode_qTerm_summable hβ z C 1).mul_left c)
  rw [actualBesselModeDD,actual_mode_qTerm_tsum hβ z C one_ne_zero,←tsum_mul_left,
      ← (actual_mode_summable hβ z C 1).2.2.tsum_sub ((actual_mode_qTerm_summable hβ z C 1).mul_left c),
      H.tsum_eq_zero_add,←tsum_mul_left]
  have h0:actualBesselModeDDTerm ((d:ℝ)/2) z C 0 1-
      c*actualModeQTerm ((d:ℝ)/2) z C 0 1=0:=by
    simp [actualBesselModeDDTerm,actualModeQTerm,actualBesselModeDTerm,actualBesselTerm]
  rw [h0,zero_add]
  exact tsum_congr (actual_mode_moment_term_shift d z C c)

theorem actual_boundary_moment_ordinary (d:ℕ) (s C c:ℝ):
    actualBesselModeDD ((d:ℝ)/2) (-s) C 1-
    c*radialQ (actualBesselMode ((d:ℝ)/2) (-s) C) (actualBesselModeD ((d:ℝ)/2) (-s) C) 1=
      -C*actualAlternating (actualBoundaryTerm d s c):=by
  rw [actual_mode_boundary_moment]
  have hEq:(fun n=>actualBoundaryTerm d (-s) c n)=
    fun n=> -((-1:ℝ)^n*actualBoundaryTerm d s c n):=by
    funext n
    unfold actualBoundaryTerm
    rw [actual_bessel_term_neg,pow_succ]
    ring
  rw [hEq,tsum_neg,actualAlternating]
  ring

theorem actual_mode_consecutive_value {β:ℝ} (hβ:0≤β) (z C:ℝ):
    actualBesselMode β z C 1-actualBesselMode (β+1) z C 1=
      (z/(4*(β+1)*(β+2)))*actualBesselMode (β+2) z C 1:=by
  simp only [actual_mode_value_series,one_pow,mul_one]
  rw [← mul_sub,← (actual_bessel_term_entire_summable hβ z).tsum_sub
    (actual_bessel_term_entire_summable (by linarith : 0≤β+1) z)]
  have H:Summable (fun n=>actualBesselTerm β z n-actualBesselTerm (β+1) z n):=
    (actual_bessel_term_entire_summable hβ z).sub (actual_bessel_term_entire_summable (by linarith) z)
  rw [H.tsum_eq_zero_add]
  have he:actualBesselTerm β z 0-actualBesselTerm (β+1) z 0=0:=by simp [actualBesselTerm]
  rw [he,zero_add]
  simp_rw [actual_bessel_consecutive_diff hβ]
  rw [tsum_mul_left]
  ring

theorem actual_mode_ordinary_pos {β s C:ℝ} (hβ:0≤β) (hs:0<s)
    (hb:s≤4*(β+1)) (hC:0<C):
    0<actualBesselMode β (-s) C 1:=by
  rw [actual_mode_value_series]
  simp only [one_pow,mul_one,actual_bessel_term_neg]
  exact mul_pos hC (actual_normalized_bessel_positive hβ hs hb)

theorem actual_mode_modified_pos {β z C:ℝ} (hβ:0≤β) (hz:0<z) (hC:0<C):
    0<actualBesselMode β z C 1:=by
  rw [actual_mode_value_series]
  simp only [one_pow,mul_one]
  exact mul_pos hC ((actual_bessel_term_entire_summable hβ z).tsum_pos
    (fun n=>(actual_bessel_term_positive hβ hz n).le) 0 (actual_bessel_term_positive hβ hz 0))

theorem actual_mode_weighted_first_summable {β:ℝ} (hβ:0≤β) (z:ℝ):
    Summable (fun n:ℕ=>(2*(n:ℝ)+1)*actualBesselTerm β z n):=by
  exact (actual_mode_summable hβ z 1 1).2.1.congr (fun n=>by simp [actualBesselModeDTerm,mul_comm])

/-- A concrete normalized entire-series provider. Every Bessel
series, both derivatives, continuity, separated ODE, normal moment
series, summability and adjacent-order recurrence in the preexisting
M structure is now proved from the explicit recursion. Only the
strictly positive first-mode derivative condition (supplied by
classical comparison until the Neumann bridge is proved) remains. -/
def actualRegularBesselFromSeries (d:ℕ) (s τ c CJ CI:ℝ)
    (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hCJ:0<CJ) (hCI:0<CI)
    (hNoZero:∀ r∈Icc (0:ℝ) 1,actualBesselModeD ((d:ℝ)/2) (-s) CJ r≠0):
    ActualRegularBesselMode d s τ c CJ CI where
  J:=actualBesselMode ((d:ℝ)/2) (-s) CJ
  Jd:=actualBesselModeD ((d:ℝ)/2) (-s) CJ
  Jdd:=actualBesselModeDD ((d:ℝ)/2) (-s) CJ
  I:=actualBesselMode ((d:ℝ)/2) (s+τ) CI
  Id:=actualBesselModeD ((d:ℝ)/2) (s+τ) CI
  Idd:=actualBesselModeDD ((d:ℝ)/2) (s+τ) CI
  Jder:=fun r _=>(actual_mode_derivatives (by positivity) (-s) CJ r).1
  Jdder:=fun r _=>(actual_mode_derivatives (by positivity) (-s) CJ r).2
  Ider:=fun r _=>(actual_mode_derivatives (by positivity) (s+τ) CI r).1
  Idder:=fun r _=>(actual_mode_derivatives (by positivity) (s+τ) CI r).2
  Jd0:=by simpa only [actual_mode_d_zero] using hCJ
  JdNoZero:=hNoZero
  Jseries:=fun r _=>by
    rw [actual_mode_value_series,show (-s)*r^2= -(s*r^2) by ring]
    simp only [actual_bessel_term_neg,actualAlternating]
  Jqseries:=fun r hr=>by
    rw [actual_mode_q_identity (by positivity),actual_mode_value_series,show (-s)*r^2= -(s*r^2) by ring]
    simp only [actual_bessel_term_neg,actualAlternating]
    have hD:((d:ℝ)+2)≠0:=by positivity
    field_simp [hr.1.ne',hD]
    <;> ring
  Iseries:=fun r _=>actual_mode_value_series _ _ _ _
  Idseries:=fun r _=>actual_mode_d_series _ _ _ _
  Iqseries:=fun r hr=>by
    rw [actual_mode_q_identity (by positivity),actual_mode_value_series]
    have hD:((d:ℝ)+2)≠0:=by positivity
    field_simp [hr.1.ne',hD]
    <;> ring
  Isum:=fun r _=>actual_bessel_term_entire_summable (by positivity) _
  Idsum:=fun r _=>actual_mode_weighted_first_summable (by positivity) _
  Iqsum:=fun r _=>actual_bessel_term_entire_summable (by positivity) _
  JODE:=fun r hr=>by
    rw [actual_mode_ODE (by positivity) (-s) CJ hr.1.ne']
    ring
  IODE:=fun r hr=>by
    rw [actual_mode_ODE (by positivity) (s+τ) CI hr.1.ne']
    ring
  Jqcont:=by
    have H:Continuous (actualBesselMode ((d:ℝ)/2+1) (-s) CJ):=
      continuous_iff_continuousAt.mpr (fun r=>(actual_mode_derivatives (by positivity) (-s) CJ r).1.continuousAt)
    have E:radialQ (actualBesselMode ((d:ℝ)/2) (-s) CJ) (actualBesselModeD ((d:ℝ)/2) (-s) CJ)=
        fun r=> -((-s)/(2*((d:ℝ)/2+1)))*actualBesselMode ((d:ℝ)/2+1) (-s) CJ r:=
      funext (actual_mode_q_identity (by positivity) (-s) CJ)
    rw [E]
    exact (continuous_const.mul H).continuousOn
  Iqcont:=by
    have H:Continuous (actualBesselMode ((d:ℝ)/2+1) (s+τ) CI):=
      continuous_iff_continuousAt.mpr (fun r=>(actual_mode_derivatives (by positivity) (s+τ) CI r).1.continuousAt)
    have E:radialQ (actualBesselMode ((d:ℝ)/2) (s+τ) CI) (actualBesselModeD ((d:ℝ)/2) (s+τ) CI)=
        fun r=> -((s+τ)/(2*((d:ℝ)/2+1)))*actualBesselMode ((d:ℝ)/2+1) (s+τ) CI r:=
      funext (actual_mode_q_identity (by positivity) (s+τ) CI)
    rw [E]
    exact (continuous_const.mul H).continuousOn
  JmomentSeries:=actual_boundary_moment_ordinary d s CJ c
  ImomentSeries:=actual_mode_boundary_moment d (s+τ) CI c
  ImomentSum:=actual_boundary_term_entire_summable d (s+τ) c
  J3:=s/(4*((d:ℝ)/2+1)*((d:ℝ)/2+2))*actualBesselMode ((d:ℝ)/2+2) (-s) CJ 1
  I3:=(s+τ)/(4*((d:ℝ)/2+1)*((d:ℝ)/2+2))*actualBesselMode ((d:ℝ)/2+2) (s+τ) CI 1
  J3pos:=by
    exact mul_pos (by positivity) (actual_mode_ordinary_pos (by positivity) hs (by linarith) hCJ)
  I3pos:=by
    exact mul_pos (by positivity) (actual_mode_modified_pos (by positivity) (by positivity) hCI)
  Jrec:=by
    have hb:0≤(d:ℝ)/2:=by positivity
    have hJ:=actual_mode_ordinary_pos hb hs (by linarith) hCJ
    have H:=actual_mode_consecutive_value hb (-s) CJ
    rw [neg_div,neg_mul] at H
    rw [actual_mode_q_identity hb]
    have E:actualBesselMode ((d:ℝ)/2+1) (-s) CJ 1=
        actualBesselMode ((d:ℝ)/2) (-s) CJ 1+
        s/(4*((d:ℝ)/2+1)*((d:ℝ)/2+2))*actualBesselMode ((d:ℝ)/2+2) (-s) CJ 1:=by
      linarith only [H]
    rw [E]
    have hD:((d:ℝ)+2)≠0:=by positivity
    field_simp [hs.ne',hJ.ne',hD]
    <;> ring
  Irec:=by
    have hb:0≤(d:ℝ)/2:=by positivity
    have hI:=actual_mode_modified_pos hb (add_pos hs hτ) hCI
    have H:=actual_mode_consecutive_value hb (s+τ) CI
    rw [actual_mode_q_identity hb]
    have E:actualBesselMode ((d:ℝ)/2+1) (s+τ) CI 1=
        actualBesselMode ((d:ℝ)/2) (s+τ) CI 1-
        (s+τ)/(4*((d:ℝ)/2+1)*((d:ℝ)/2+2))*actualBesselMode ((d:ℝ)/2+2) (s+τ) CI 1:=by
      linarith only [H]
    rw [E]
    have hD:((d:ℝ)+2)≠0:=by positivity
    field_simp [(add_pos hs hτ).ne',hI.ne',hD]
    <;> ring

#print axioms actual_mode_boundary_moment
#print axioms actual_mode_consecutive_value
#print axioms actualRegularBesselFromSeries
end
end ChasmanFreePlate
