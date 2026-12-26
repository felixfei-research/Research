import KleinGordonPureCubicSineModes

open Set Filter Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 1800000

/-- The original source coefficient in the third sine mode at each
actual even degree is exactly the difference of successive normalized
third-mode coefficients. This is the manuscript endpoint identity
at the coefficient level, before any infinite limit. -/
theorem cubic_third_source_difference (m : ℕ) :
    (firstOddResonance:ℂ)^(2*m+2)*actualSourceThirdCoeff pureCubicCoefficient (2*m+2)=
    (8*(firstOddResonance:ℂ))*((cubicX m:ℂ)-(cubicX (m+1):ℂ)) := by
  have he := constructedBorel_noncentral pureCubicCoefficient (2*m+2) (by omega) 3 (by decide) (by decide)
  rw [show 2*m+2-2=2*m by omega] at he
  norm_num at he
  unfold actualSourceThirdCoeff
  rw [←he]
  have hW (k : ℕ) : (cubicX k:ℂ)=(2*Complex.I)*cubicW k 3 :=
    sineCoordinate_real _ (cubicW_imag k) 3
  rw [hW m,hW (m+1)]
  rw [cubicW_inverse m,show 2*m+2=2*(m+1) by omega,cubicW_inverse (m+1)]
  simp only [scalarFourier_apply_mul]
  -- Use exact scaling, mu^(2m+2)=8^(m+1), rather than approximate mu.
  have hmu : (firstOddResonance:ℂ)^(2*m+2)=(8:ℂ)^(m+1) := by
    rw [show 2*m+2=2*(m+1) by omega,pow_mul,cubic_mu_sq]
  rw [show 2*(m+1)=2*m+2 by omega,hmu,pow_succ]
  -- Re-express all occurrences through the original coefficients.
  -- The inverse scaling substitution on the left above is avoided
  -- on the right by the exact normalized sine-coordinate formula.
  field_simp [cubic_mu_ne,pow_ne_zero _ (by norm_num : (8:ℂ)≠0)] <;> ring

theorem cubic_stokes_even_term (m : ℕ) :
    stokesThirdSeriesTerm pureCubicCoefficient (2*m)=
      ((8*Real.pi:ℝ):ℂ)*Complex.I*((cubicX (m+1):ℂ)-(cubicX m:ℂ)) := by
  have h := stokes_third_term_exact pureCubicCoefficient (2*m+2) (by omega)
  change stokesThirdSeriesTerm pureCubicCoefficient (2*m)=_ at h
  rw [h,cubic_third_source_difference m]
  push_cast
  calc
    _ = (8*(Real.pi:ℂ))*Complex.I*((cubicX (m+1):ℂ)-(cubicX m:ℂ))*
        ((firstOddResonance:ℂ)*(firstOddResonance:ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ cubic_mu_ne,mul_one]

theorem cubic_stokes_odd_term (m : ℕ) :
    stokesThirdSeriesTerm pureCubicCoefficient (2*m+1)=0 := by
  have h := stokes_third_term_exact pureCubicCoefficient (2*m+1+2) (by omega)
  change stokesThirdSeriesTerm pureCubicCoefficient (2*m+1)=_ at h
  rw [h]
  unfold actualSourceThirdCoeff
  rw [taylorParity_borelSource pureCubicCoefficient _ (constructedBorel_taylor_even _) _ (by omega)]
  simp

theorem cubic_stokes_exact_partial (m : ℕ) :
    (∑ k∈Finset.range (2*m),stokesThirdSeriesTerm pureCubicCoefficient k)=
      ((8*Real.pi:ℝ):ℂ)*Complex.I*((cubicX m:ℂ)-(cubicX 0:ℂ)) := by
  rw [sum_even_range_even _ cubic_stokes_odd_term]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,cubic_stokes_even_term]
    push_cast
    ring

theorem cubic_stokes_sum_of_actual_limit (L : ℝ)
    (hL : Tendsto cubicX atTop (nhds L))
    (hs : Summable (stokesThirdSeriesTerm pureCubicCoefficient)) :
    ∑' k,stokesThirdSeriesTerm pureCubicCoefficient k=
      ((8*Real.pi:ℝ):ℂ)*Complex.I*((L:ℂ)-(cubicX 0:ℂ)) := by
  have h2 : Tendsto (fun m:ℕ=>2*m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b,fun a ha=>by omega⟩
  have hsum := (hs.hasSum.tendsto_sum_nat).comp h2
  have hlim : Tendsto (fun m:ℕ=>((8*Real.pi:ℝ):ℂ)*Complex.I*((cubicX m:ℂ)-(cubicX 0:ℂ)))
      atTop (nhds (((8*Real.pi:ℝ):ℂ)*Complex.I*((L:ℂ)-(cubicX 0:ℂ)))) :=
    ((Complex.continuous_ofReal.tendsto L).comp hL).sub_const _ |>.const_mul _
  have he : (fun m:ℕ=>∑ k∈Finset.range (2*m),stokesThirdSeriesTerm pureCubicCoefficient k)=
      (fun m:ℕ=>((8*Real.pi:ℝ):ℂ)*Complex.I*((cubicX m:ℂ)-(cubicX 0:ℂ))) :=
    funext cubic_stokes_exact_partial
  change Tendsto (fun m:ℕ=>∑ k∈Finset.range (2*m),stokesThirdSeriesTerm pureCubicCoefficient k) _ _ at hsum
  rw [he] at hsum
  exact tendsto_nhds_unique hsum hlim

end KGActual
#print axioms KGActual.cubic_third_source_difference
#print axioms KGActual.cubic_stokes_exact_partial
#print axioms KGActual.cubic_stokes_sum_of_actual_limit
