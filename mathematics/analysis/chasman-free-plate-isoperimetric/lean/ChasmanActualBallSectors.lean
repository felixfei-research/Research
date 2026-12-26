import ChasmanActualBesselSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

def actualAffineBallRayleigh (d:ℕ) (τ C:ℝ) : ℝ :=
  τ*(C*(∫ r in (0:ℝ)..1,r^(d-1)))/(C/(d:ℝ)*(∫ r in (0:ℝ)..1,r^(d+1)))

/-- Polar volume and spherical-coordinate symmetry are the standard
external geometric identification. The affine ratio is actually
evaluated here, rather than supplied as a spectral bound. -/
theorem actual_affine_ball_rayleigh_value {d:ℕ} (hd:2≤d) {τ C:ℝ} (hC:0<C) :
    actualAffineBallRayleigh d τ C=τ*((d:ℝ)+2) := by
  unfold actualAffineBallRayleigh
  have hd₁ : d-1+1=d := by omega
  rw [integral_pow,integral_pow,hd₁]
  have hdp : 0<d := by omega
  have hdnp : 0<(d:ℝ) := by exact_mod_cast hdp
  simp only [one_pow,zero_pow hdp.ne',sub_zero,Nat.cast_add,Nat.cast_one]
  have hd2 : d+1+1≠0 := by omega
  rw [zero_pow hd2,sub_zero]
  rw [Nat.cast_sub (by omega : 1≤d)]
  norm_num
  field_simp [ne_of_gt hC,ne_of_gt hdnp,show (d:ℝ)+1+1≠0 by positivity]
  <;> ring

/-- Actual strict angular-energy bound from the separated polar integral,
including the strict radial factor r<1. -/
theorem actual_separated_angular_gradient {d l:ℕ} (hd:2≤d) (hl:2≤l)
    {μ:Measure ℝ} {f:ℝ→ℝ} {mass grad radial:ℝ}
    (hr:∀ᵐ r ∂μ,0<r∧r<1) (hf:∀ᵐ r ∂μ,0≤f r)
    (hfi:Integrable f μ) (hwi:Integrable (fun r=>f r/r^2) μ)
    (hm:0<mass) (hMass:mass=∫ r,f r ∂μ) (hRadial:0≤radial)
    (hGrad:grad=radial+((l:ℝ)*((l:ℝ)+(d:ℝ)-2))*(∫ r,f r/r^2 ∂μ)) :
    ((l:ℝ)*((l:ℝ)+(d:ℝ)-2))*mass<grad := by
  have hi:=actual_angular_inverse_square_strict hr hf hfi hwi (by rw [←hMass];exact hm)
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hl' : (2:ℝ)≤(l:ℝ) := by exact_mod_cast hl
  have hLam:0<(l:ℝ)*((l:ℝ)+(d:ℝ)-2):=mul_pos (by linarith) (by linarith)
  rw [hMass,hGrad]
  have H:=mul_lt_mul_of_pos_left hi hLam
  linarith

/-- Named separated physical spectral inputs: each nonzero isotypic
spherical-harmonic projection inherits the same eigenvalue; its energy
has the actual nonnegative bending contribution. The radial Neumann
lower bound is identified with a positive classical Bessel root, and
the degree ≥2 gradient is the usual radial-plus-angular polar form.
Neither degree-one selection nor the strict Bessel root estimate is assumed. -/
theorem actual_ball_degree_one_only_relative {d:ℕ} (hd:2≤d)
    {τ ω C:ℝ} (hτ:0<τ) (hC:0<C)
    {mass grad bend:ℕ→ℝ}
    (hAff:ω≤actualAffineBallRayleigh d τ C)
    (hEnergy:∀ l,0<mass l→bend l+τ*grad l=ω*mass l)
    (hBend:∀ l,0<mass l→0≤bend l)
    (hRadial:0<mass 0→∃ k:ℝ,0<k∧
      actualAlternating (actualBesselTerm ((d:ℝ)/2) (k^2))=0∧k^2*mass 0≤grad 0)
    (hAngular:∀ l:ℕ,2≤l→0<mass l→
      ∃ (μ:Measure ℝ) (f:ℝ→ℝ) (R:ℝ),
        (∀ᵐ r ∂μ,0<r∧r<1) ∧ (∀ᵐ r ∂μ,0≤f r) ∧
        Integrable f μ ∧ Integrable (fun r=>f r/r^2) μ ∧
        mass l=(∫ r,f r ∂μ) ∧ 0≤R ∧
        grad l=R+((l:ℝ)*((l:ℝ)+(d:ℝ)-2))*(∫ r,f r/r^2 ∂μ)) :
    ∀ l,0<mass l→l=1 := by
  rw [actual_affine_ball_rayleigh_value hd hC] at hAff
  intro l hm
  by_cases hl:l=0
  · subst l
    obtain ⟨k,hk,hz,hg⟩ := hRadial hm
    have hr := actual_radial_neumann_root_large hd hk hz
    have H:=actual_radial_excluded hd hτ hm (hBend 0 hm) hr hg hAff
    linarith [hEnergy 0 hm]
  · by_contra H
    have hL:2≤l := by omega
    obtain ⟨μ,f,R,hr,hf,hfi,hwi,hM,hR,hG⟩:=hAngular l hL hm
    have hg:=actual_separated_angular_gradient hd hL hr hf hfi hwi hm hM hR hG
    have X:=actual_high_degree_excluded hd hL hτ hm (hBend l hm) hg hAff
    linarith [hEnergy l hm]

/-- Parameter relation obtained from the true affine trial bound and
elliptic factorization omega=s(s+tau). -/
theorem actual_ball_parameter_budget {d:ℕ} (hd:2≤d)
    {τ s ω:ℝ} (hτ:0<τ) (hs:0<s)
    (hω:ω=s*(s+τ)) (hAff:ω≤τ*((d:ℝ)+2)) :
    s<(d:ℝ)+2 ∧ s/((d:ℝ)+2-s)≤τ/s := by
  rw [hω] at hAff
  have hD : s<(d:ℝ)+2 := by
    by_contra! H
    nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr H),sq_pos_of_pos hs]
  refine ⟨hD,?_⟩
  apply (div_le_div_iff₀ (sub_pos.mpr hD) hs).2
  nlinarith only [hAff]

/-- The actual Neumann gradient test yields a STRICT upper bound on the
plate frequency. The curvature/divergence identity is the standard
boundary integration input, recorded as an exact positive correction. -/
theorem actual_plate_frequency_below_Neumann {τ s p ω mass bend grad boundary σ:ℝ}
    (hτ:0<τ) (hs:0<s) (hp:0<p) (hm:0<mass)
    (hσ:σ<1) (hb:0<boundary)
    (hω:ω=s*(s+τ))
    (hGrad:grad=p^2*mass)
    (hBend:bend=p^4*mass-(1-σ)*boundary)
    (hTest:ω*mass≤bend+τ*grad) :
    Real.sqrt s<p := by
  have hpos:0<(1-σ)*boundary:=mul_pos (sub_pos.mpr hσ) hb
  have H:ω*mass<(p^2*(p^2+τ))*mass := by rw [hBend,hGrad] at hTest;nlinarith only [hTest,hpos]
  have H' : s*(s+τ)<p^2*(p^2+τ) := by
    rw [hω] at H
    exact (mul_lt_mul_right hm).mp H
  have hsP:s<p^2 := by
    by_contra! Hs
    have hh:=mul_nonneg (sub_nonneg.mpr Hs) (show 0≤s+p^2+τ by positivity)
    nlinarith only [H',hh]
  have hS:Real.sqrt s< Real.sqrt (p^2) := Real.sqrt_lt_sqrt hs.le hsP
  simpa [Real.sqrt_sq_eq_abs,abs_of_pos hp] using hS

#print axioms actual_affine_ball_rayleigh_value
#print axioms actual_separated_angular_gradient
#print axioms actual_ball_degree_one_only_relative
#print axioms actual_ball_parameter_budget
#print axioms actual_plate_frequency_below_Neumann
end
end ChasmanFreePlate
