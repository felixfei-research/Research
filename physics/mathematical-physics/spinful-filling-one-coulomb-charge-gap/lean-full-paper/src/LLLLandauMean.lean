import LLLLandauOscillation
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology

def landauWeightedMean {L : ℝ} (a : ℝ) (k : ℤ) (u : LandauL2 L) : ℂ :=
  (L:ℂ)⁻¹ * landauPair (fun p => (landauIF a k p.1:ℂ)*landauCharacter a k p.2) u

theorem landau_weighted_mean_cont {L : ℝ} (a : ℝ) (k : ℤ) :
    Continuous (landauWeightedMean (L:=L) a k) :=
  continuous_const.mul (landau_pair_continuous _)

theorem landau_weighted_mean_actual {f : ℝ × ℝ → ℂ} (hf : Continuous f) (L a : ℝ) (k : ℤ) :
    landauWeightedMean a k (landauToLp L f) =
      (L:ℂ)⁻¹ * ∫ x, landauWeightedCoeff L a k f x ∂landauLineMeasure L := by
  unfold landauWeightedMean
  have hIF : Continuous (fun p : ℝ × ℝ => (landauIF a k p.1:ℂ)) := by
    unfold landauIF
    fun_prop
  have htest : Continuous (fun p : ℝ × ℝ => (landauIF a k p.1:ℂ)*landauCharacter a k p.2) :=
    hIF.mul ((landau_character_cont a k).comp continuous_snd)
  rw [landau_pair_actual hf htest]
  have hP := htest.mul hf
  have hI := landau_square_integrable hP L
  unfold landauSquareMeasure at hI ⊢
  rw [integral_prod _ hI]
  congr 1
  congr 1
  funext x
  simp_rw [landauWeightedCoeff,landauCoeff,mul_assoc,integral_const_mul]

theorem landau_line_mass {L : ℝ} (hL : 0≤L) :
    (landauLineMeasure L).real univ=L := by
  simp [landauLineMeasure,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hL]

theorem landau_weighted_mean_error {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {L a : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi) (ht : landauTwisted L f)
    (k : ℤ) {x : ℝ} (hx : x∈Icc 0 L) :
    ‖landauWeightedCoeff L a k f x-landauWeightedMean a k (landauToLp L f)‖ ≤
      ∫ t,‖landauWeightedCoeff L a k (landauResidual f) t‖ ∂landauLineMeasure L := by
  rw [landau_weighted_mean_actual hf.continuous L a k]
  let W := landauWeightedCoeff L a k f
  let B := ∫ t,‖landauWeightedCoeff L a k (landauResidual f) t‖ ∂landauLineMeasure L
  have Iw := landau_weighted_coeff_integrable hf.continuous L a k
  have Ih : Integrable (fun t=>W x-W t) (landauLineMeasure L) := (integrable_const _).sub Iw
  have E : W x-(L:ℂ)⁻¹*(∫ t,W t ∂landauLineMeasure L) =
      (L:ℂ)⁻¹ * ∫ t,W x-W t ∂landauLineMeasure L := by
    rw [integral_sub (integrable_const _) Iw,integral_const,landau_line_mass hL.le,Complex.real_smul]
    have h : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    field_simp
    rfl
  change ‖W x-(L:ℂ)⁻¹*(∫ t,W t ∂landauLineMeasure L)‖ ≤ B
  rw [E,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hL.le]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
  have HB : (∫ t,‖W x-W t‖ ∂landauLineMeasure L) ≤ ∫ _ : ℝ, B ∂landauLineMeasure L := by
    apply integral_mono_ae Ih.norm (integrable_const _)
    unfold landauLineMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm
    exact landau_weighted_oscillation hf hL.le hd ht k hx (Ioc_subset_Icc_self htm)
  apply le_trans (mul_le_mul_of_nonneg_left HB (by positivity))
  rw [integral_const,landau_line_mass hL.le,smul_eq_mul]
  field_simp
  exact le_rfl

#print axioms landau_weighted_mean_actual
#print axioms landau_weighted_mean_error
end
end LLLCharge
