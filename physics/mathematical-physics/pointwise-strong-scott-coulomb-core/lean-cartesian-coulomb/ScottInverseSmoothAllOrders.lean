import ScottCompactGraphCore

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform
variable {d:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 1500000

theorem inv_weight_all_moments (f:Space d→E)(hi:Integrable f)(h:∀ m:ℕ,Integrable (fun k=>‖k‖^m*‖f k‖))(n:ℕ):
    Integrable (fun k=>‖k‖^n*‖invDerivativeWeight f k‖):=by
  apply ((h (n+1)).const_mul (2*Real.pi)).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul (inv_weight_ae_measurable hi.1).norm)
  filter_upwards [] with k
  change ‖‖k‖^n*‖invDerivativeWeight f k‖‖≤(2*Real.pi)*(‖k‖^(n+1)*‖f k‖)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  calc
    _≤‖k‖^n*((2*Real.pi)*‖k‖*‖f k‖):=mul_le_mul_of_nonneg_left (inv_weight_norm_le f k) (pow_nonneg (norm_nonneg _) _)
    _=_:=by rw [pow_succ];ring

/-- The actual inverse integral is C^n for every finite n when all moments
 are integrable; the induction uses the already proved genuine Fréchet
 derivative for arbitrary complete complex Banach values. -/
theorem inverse_contDiff_nat (N:ℕ)(f:Space d→E)(hi:Integrable f)(h:∀ m:ℕ,Integrable (fun k=>‖k‖^m*‖f k‖)):
    ContDiff ℝ N (𝓕⁻ f):=by
  induction N generalizing E with
  | zero =>
    exact contDiff_zero.mpr (inverse_continuous f hi)
  | succ N IH =>
    have hm:Integrable (fun k=>‖k‖*‖f k‖):=by simpa using h 1
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(inverse_hilbert_hasFDerivAt f hi hm x).differentiableAt,by simp,?_⟩
    rw [inverse_fderiv_eq f hi hm]
    exact IH (invDerivativeWeight f) (inv_weight_integrable f hi hm) (inv_weight_all_moments f hi h)

theorem inverse_contDiff_infty (f:Space d→E)(hi:Integrable f)(h:∀ m:ℕ,Integrable (fun k=>‖k‖^m*‖f k‖)):
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕⁻ f):=contDiff_infty.mpr (fun n=>inverse_contDiff_nat n f hi h)

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))

theorem band_physical_infty (u:L)(n:ℕ):ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandPhysical u n):=
  inverse_contDiff_infty _ (spectral_cut_integrable _ (Lp.memLp _) n) (spectral_cut_moments _ (Lp.memLp _) n)

theorem cutoff_infty (n:ℕ):ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dilatedCutoff d n):=
  (fixedBump d).contDiff.comp (contDiff_const.smul contDiff_id)

theorem cutoff_band_infty (u:L)(m n:ℕ):ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoffField (bandPhysical u m) n):=
  (cutoff_infty n).smul (band_physical_infty u m)

end
end ScottKinetic
#print axioms ScottKinetic.inverse_contDiff_nat
#print axioms ScottKinetic.band_physical_infty
#print axioms ScottKinetic.cutoff_band_infty
