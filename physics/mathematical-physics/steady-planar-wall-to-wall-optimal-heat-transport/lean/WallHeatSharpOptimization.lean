import WallHeatLogMultiscale
open Real
noncomputable section
namespace PlanarWallHeat

def g (eps : ℝ) := eps^(1/3:ℝ)*(Real.log (1/eps))^(4/3:ℝ)

/-- The exact optimization scale from Section 4 has cube eps log^4. -/
theorem actual_optimization_scale_cube (eps : ℝ) (heps : 0<eps) (heps1 : eps<1) :
    g eps^3=eps*(Real.log (1/eps))^4 := by
  have h1 : 1<1/eps := by apply (lt_div_iff₀ heps).mpr; simpa using heps1
  have hlog : 0<Real.log (1/eps) := Real.log_pos h1
  unfold g
  rw [mul_pow,← Real.rpow_natCast,← Real.rpow_natCast,
    ← Real.rpow_mul heps.le,← Real.rpow_mul hlog.le]
  norm_num

/-- Once log(1/eps) is sufficiently large, the exact logarithmic loss
of the chosen g_eps is at most half of its principal exponent. -/
theorem actual_log_cutoff (eps A : ℝ) (heps : 0<eps) (heps1 : eps<1)
    (hA : 0<A) (hsmall : 256≤Real.log (1/eps)) (hAg : A<g eps) :
    Real.log (1/eps)/6≤Real.log (1/A) := by
  let H := Real.log (1/eps)
  have hH : 0<H := by unfold H; linarith
  have hHg : 256≤H := hsmall
  have hlog := Real.log_le_rpow_div hH.le (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at hlog
  have hs := Real.sq_sqrt hH.le
  have hs16 : 16≤Real.sqrt H := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hs]
    norm_num
    exact hHg
  have ht : Real.log H≤H/8 := by
    have hm := mul_le_mul_of_nonneg_right hs16 (Real.sqrt_nonneg H)
    nlinarith only [hlog,hs,hm]
  have hg : 0<g eps := by unfold g; positivity
  have hlogA := Real.log_le_log hA hAg.le
  unfold g at hlogA
  have h1 : Real.log (1/eps)= -Real.log eps := by rw [one_div,Real.log_inv]
  rw [Real.log_mul (by positivity : eps^(1/3:ℝ)≠0)
    (by positivity : (Real.log (1/eps))^(4/3:ℝ)≠0),
    Real.log_rpow heps,Real.log_rpow hH] at hlogA
  rw [h1,show Real.log (1/A) = -Real.log A by rw [one_div,Real.log_inv]]
  unfold H at ht
  nlinarith only [hlogA,ht,h1]

/-- Squaring the actual positive multiscale estimate provides the
reciprocal A² lower energy-product bound in the pair formulation. -/
theorem actual_energy_product_for_optimization (A B k : ℝ)
    (hA : 0<A) (hB : 0≤B) (hk : 0≤k)
    (hStrong : k*(Real.log (1/A))^2≤A*Real.sqrt B) :
    k^2*(Real.log (1/A))^4≤A^2*B := by
  have hh := pow_le_pow_left₀ (by positivity : 0≤k*(Real.log (1/A))^2) hStrong 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hB] at hh
  nlinarith only [hh]

/-- The actual pair denominator has the matching logarithmic order:
A+eps B≥ min(1,k/6^4)*g_eps. Positive k is the coefficient after
squaring the multiscale estimate. The hypotheses are exactly those
supplied when the small-A branch applies. -/
theorem actual_pair_optimization (eps A B k astar : ℝ)
    (heps : 0<eps) (heps1 : eps<1) (hA : 0<A) (hB : 0≤B) (hk : 0<k)
    (hsmall : 256≤Real.log (1/eps)) (hgsmall : g eps≤astar)
    (hmult : A≤astar → k*(Real.log (1/A))^4≤A^2*B) :
    min 1 (k/6^4)*g eps≤A+eps*B := by
  let c := min 1 (k/6^4)
  have hc : 0<c := by unfold c; positivity
  have hc1 : c≤1 := min_le_left _ _
  have hck : c≤k/6^4 := min_le_right _ _
  have hg : 0<g eps := by
    unfold g
    have hlog : 0<Real.log (1/eps) := by linarith
    positivity
  change c*g eps≤A+eps*B
  by_cases hcase : g eps≤A
  · calc
      _ ≤ 1*g eps := mul_le_mul_of_nonneg_right hc1 hg.le
      _ ≤ _ := by nlinarith only [hcase,mul_nonneg heps.le hB]
  have hAg : A<g eps := lt_of_not_ge hcase
  have hlogA := actual_log_cutoff eps A heps heps1 hA hsmall hAg
  have hlog0 : 0≤Real.log (1/eps)/6 := by linarith
  have hpowlog := pow_le_pow_left₀ hlog0 hlogA 4
  have hmul := mul_le_mul_of_nonneg_left hpowlog hk.le
  have hmain := hmult (hAg.le.trans hgsmall)
  have hscaled : (k/6^4)*((Real.log (1/eps))^4*eps)≤A^2*(eps*B) := by
    have h := mul_le_mul_of_nonneg_left (hmul.trans hmain) heps.le
    nlinarith only [h]
  have hg3 := actual_optimization_scale_cube eps heps heps1
  have hscaled' : (k/6^4)*g eps^3≤A^2*(eps*B) := by rw [hg3]; nlinarith only [hscaled]
  have hc3 : c^3≤k/6^4 := by
    have hh : c^2≤1 := by simpa using pow_le_pow_left₀ hc.le hc1 2
    have hp := mul_le_mul_of_nonneg_left hh hc.le
    nlinarith only [hp,hck]
  have htarget : (c*g eps)^3≤(A+eps*B)^3 := by
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hg.le 3)
    have h2 : A^2*(eps*B)≤(A+eps*B)^3 := by
      have hAB : 0≤eps*B := mul_nonneg heps.le hB
      calc
        _ ≤ (A+eps*B)^2*(eps*B) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hA.le (by linarith) 2) hAB
        _ ≤ (A+eps*B)^2*(A+eps*B) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = _ := by ring
    exact h1.trans (hscaled'.trans h2)
  by_contra! hn
  have hstrict := pow_lt_pow_left₀ hn (by positivity : 0≤A+eps*B) (by decide : (3:ℕ)≠0)
  exact (not_lt_of_ge htarget) hstrict

#print axioms actual_optimization_scale_cube
#print axioms actual_log_cutoff
#print axioms actual_energy_product_for_optimization
#print axioms actual_pair_optimization
end PlanarWallHeat

