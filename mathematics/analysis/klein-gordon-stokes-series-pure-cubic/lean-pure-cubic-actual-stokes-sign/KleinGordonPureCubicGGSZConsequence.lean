import KleinGordonPureCubicPhysicalNonzero

open Set Filter
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1400000

/-- The original GGSZ (3.13) estimate uses the sine l¹ norm of
the first τ derivative of the remainder, not merely pointwise
coordinates. Its n≥1 multiplier controls the entire Wiener norm. -/
theorem ggsz_first_weight_sine_bound (v : Wiener) (h : ∀ n : ℤ,v (-n)= -v n)
    (hS : Summable (fun n : ℕ+=>((n:ℕ):ℝ)*‖(2*Complex.I)*v ((n:ℕ):ℤ)‖))
    (B : ℝ) (hB : (∑' n : ℕ+,((n:ℕ):ℝ)*‖(2*Complex.I)*v ((n:ℕ):ℤ)‖)≤B) :
    ‖v‖≤B := by
  rw [ggsz_sine_wiener_norm v h]
  have hs : Summable (fun n : ℕ+=>‖v ((n:ℕ):ℤ)‖) :=
    (wiener_summable v).comp_injective (fun a b hab=>by exact Subtype.ext (Int.ofNat_inj.mp hab))
  have hss : Summable (fun n : ℕ+=>‖(2*Complex.I)*v ((n:ℕ):ℤ)‖) := by
    simp only [norm_mul]
    exact hs.mul_left _
  refine (hss.tsum_le_tsum (fun n=> ?_) hS).trans hB
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact_mod_cast n.pos

/-- Derive the actual named asymptotic limit from the original
external GGSZ remainder identity and its first-sine-derivative
estimate. No unstated strong convergence is assumed. -/
theorem ggsz_named_limit_of_first_weight_remainder (Gu Gs : ℂ→Wiener) (χ : ℝ→Wiener)
    (Cin : ℂ) (R M : ℝ) (hR : 0<R) (hM : 0≤M)
    (hEq : ∀ r:ℝ,R<r→Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) •
      (Gu (r:ℂ)-Gs (r:ℂ))=Cin • thirdSineVector+χ r)
    (hOdd : ∀ r:ℝ,R<r→∀ n:ℤ,χ r (-n)= -χ r n)
    (hS : ∀ r:ℝ,R<r→Summable (fun n : ℕ+=>((n:ℕ):ℝ)*‖(2*Complex.I)*χ r ((n:ℕ):ℤ)‖))
    (hB : ∀ r:ℝ,R<r→(∑' n : ℕ+,((n:ℕ):ℝ)*‖(2*Complex.I)*χ r ((n:ℕ):ℤ)‖)≤M/r) :
    Tendsto (fun r:ℝ=>Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) • (Gu (r:ℂ)-Gs (r:ℂ)))
      atTop (nhds (Cin • thirdSineVector)) := by
  have hχ : Tendsto χ atTop (nhds 0) := by
    apply tendsto_zero_of_inverse_power_bound χ R M (-1) (by norm_num)
    intro r hr
    rw [Real.rpow_neg_one,←div_eq_mul_inv]
    exact ggsz_first_weight_sine_bound (χ r) (hOdd r hr) (hS r hr) (M/r) (hB r hr)
  have h0 : Tendsto (fun _ : ℝ=>Cin • thirdSineVector) atTop (nhds (Cin • thirdSineVector)) := tendsto_const_nhds
  have h := h0.add hχ
  have he : (fun r:ℝ=>Cin • thirdSineVector+χ r)=ᶠ[atTop]
      (fun r:ℝ=>Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) •
        (Gu (r:ℂ)-Gs (r:ℂ))) := by
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (hEq r hr).symm
  simpa using h.congr' he

/-- The exact external GGSZ no-small-single-bump implication of
Theorem 1.3 and §1.2 is applicable to the actual **nonzero** pure
cubic coefficient. The external criterion is kept as an explicit
predicate P, not a claim to have formalized the PDE existence or
the spatial-dynamics theorem in Lean. -/
theorem ggsz_pure_cubic_external_criterion
    (Gu Gs : ℂ→Wiener) (T κ : ℝ) (hT : 0<T) (hκ : 0≤κ)
    (hu : GGSZProfile (shiftedOddCoefficient pureCubicCoefficient) Gu (-Complex.I) T κ)
    (hs : GGSZProfile (shiftedOddCoefficient pureCubicCoefficient) Gs Complex.I T κ)
    (Cin : ℂ) (hExternal : Tendsto
      (fun r:ℝ=>Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) • (Gu (r:ℂ)-Gs (r:ℂ)))
      atTop (nhds (Cin • thirdSineVector))) (P : Prop) (hCriterion : Cin≠0→P) :
    P :=
  hCriterion (ggsz_pure_cubic_physical_nonzero Gu Gs T κ hT hκ hu hs Cin hExternal).2.2

end KGActual
#print axioms KGActual.ggsz_named_limit_of_first_weight_remainder
#print axioms KGActual.ggsz_pure_cubic_external_criterion
