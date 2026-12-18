import GinibreBulkGaussianApproximation

open MeasureTheory Filter Set Real Complex
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real FourierTransform
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

def bulkGaussianEvalAvg (n : ℕ) (y₀ u v δ : ℝ) (hδ : 0 < δ) :=
  bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
    (bulkPN n y₀ (bulkBandThreshold 2) (bulkSchwartzLp (bulkGaussianMean v δ hδ)))

def bulkGaussianEvalLimit (y₀ u v δ : ℝ) (hδ : 0 < δ) :=
  bulkLimitTranslationStar y₀ 2 (by norm_num) u
    (bulkDefLimitCutoff y₀ (bulkBandThreshold 2) (bulkSchwartzLp (bulkGaussianMean v δ hδ)))

def bulkEvalSmoothingBound (u δ : ℝ) :=
  2*Real.exp (|u| * Real.sqrt 2)*(√δ * bulkGaussianMoment)

theorem bulkEval_near_gaussian (n : ℕ) (y₀ u v δ : ℝ) (hδ : 0 < δ) :
    ‖bulkFiniteEval n y₀ u v - bulkGaussianEvalAvg n y₀ u v δ hδ‖ ≤ bulkEvalSmoothingBound u δ := by
  unfold bulkEvalSmoothingBound
  have hM := bulkGaussianMoment_nonneg
  apply bulk_norm_le_of_all_pairing _ _ (by positivity)
  intro f
  let T := bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
  let g := bulkFiniteSchwartz n y₀ (T f)
  unfold bulkFiniteEval bulkGaussianEvalAvg
  rw [inner_sub_left,← bulkFiniteTranslation_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, bulkRawEvaluationVector_apply,
    ← bulkFiniteProjection_selfadjoint,ContinuousLinearMap.adjoint_inner_left,← bulkFiniteSchwartz_toLp]
  change ‖g v - ⟪bulkSchwartzLp (bulkGaussianMean v δ hδ),bulkSchwartzLp g⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖bulkSchwartzLp (bulkD g)‖ * (√δ * bulkGaussianMoment) := bulkGaussianMean_diff g v δ hδ
    _ ≤ (2 * ‖bulkSchwartzLp g‖) * (√δ * bulkGaussianMoment) :=
      mul_le_mul_of_nonneg_right (bulkFiniteDerivativeCore _ _ _) (by positivity)
    _ ≤ (2*(Real.exp (|u| * Real.sqrt 2)*‖f‖))*(√δ * bulkGaussianMoment) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold g
      rw [bulkFiniteSchwartz_toLp]
      exact (bulkDefFiniteCutoff_contracts _ _ _ _ _).trans (bulkFiniteTranslation_bound _ _ _ _ _ _ _)
    _ = _ := by ring

theorem bulkGaussianEvalAvg_tendsto (y₀ u v δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => bulkGaussianEvalAvg n y₀ u v δ hδ) atTop (𝓝 (bulkGaussianEvalLimit y₀ u v δ hδ)) := by
  let x := bulkSchwartzLp (bulkGaussianMean v δ hδ)
  let P := bulkDefLimitCutoff y₀ (bulkBandThreshold 2)
  let Pn := fun n => bulkPN n y₀ (bulkBandThreshold 2)
  let Tn := fun n => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
  let T := bulkLimitTranslationStar y₀ 2 (by norm_num) u
  have hx : Tendsto (fun n => Pn n x) atTop (𝓝 (P x)) :=
    bulk_actual_physical_band_projection_limit y₀ 2 (by norm_num) x
  have hT : Tendsto (fun n => Tn n (P x)) atTop (𝓝 (T (P x))) :=
    bulk_actual_translationStar_strong y₀ 2 (by norm_num) u (P x)
  have hzero : Tendsto (fun n => Tn n (Pn n x - P x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => bulkFiniteTranslationStar_bound _ _ _ _ _ _ _) ?_
    simpa using ((hx.sub (tendsto_const_nhds (x := P x))).norm.const_mul
      (Real.exp (|u| * Real.sqrt 2)))
  change Tendsto (fun n => Tn n (Pn n x)) atTop (𝓝 (T (P x)))
  simpa [map_sub] using hzero.add hT

lemma bulkGaussianMean_fourier_L2_ae (v δ : ℝ) (hδ : 0 < δ) :
    bulkFourierL2Unitary (bulkSchwartzLp (bulkGaussianMean v δ hδ)) =ᵐ[volume]
      fun p => Complex.exp (-(π:ℂ)*(δ*p)^2 - (2*π*v*p:ℝ)*Complex.I) := by
  change bulkFourierL2 (bulkSchwartzLp (bulkGaussianMean v δ hδ)) =ᵐ[volume] _
  rw [bulkFourierL2_schwartz]
  filter_upwards [SchwartzMap.coeFn_toLp (bulkSchwartzFourier (bulkGaussianMean v δ hδ)) 2 volume] with p hp
  change bulkSchwartzLp _ p = _ at hp
  rw [hp]
  simpa [bulkSchwartzFourier] using bulkGaussianMean_fourier v δ hδ p

def bulkEvalSymbol (y₀ u v p : ℝ) : ℂ :=
  if bulkEnergy y₀ p < 2 then
    Complex.exp (u*Complex.I*bulkShiftPhase y₀ p (-1) - (2*π*v*p:ℝ)*Complex.I)
  else 0

lemma bulkGaussianEvalLimit_fourier (y₀ u v δ : ℝ) (hδ : 0 < δ) :
    bulkFourierL2Unitary (bulkGaussianEvalLimit y₀ u v δ hδ) =ᵐ[volume]
      fun p => Complex.exp (-(π:ℂ)*(δ*p)^2) * bulkEvalSymbol y₀ u v p := by
  let x := bulkSchwartzLp (bulkGaussianMean v δ hδ)
  let P := bulkDefLimitCutoff y₀ (bulkBandThreshold 2)
  filter_upwards [bulkLimitTranslationStar_ae y₀ 2 (by norm_num) u (P x),
    bulkDefLimitCutoff_ae_e y₀ 2 (by norm_num) x, bulkGaussianMean_fourier_L2_ae v δ hδ] with p h₁ h₂ h₃
  unfold bulkGaussianEvalLimit bulkEvalSymbol
  change bulkFourierL2Unitary (bulkLimitTranslationStar y₀ 2 (by norm_num) u (P x)) p = _
  rw [h₁]
  change _ * bulkFourierL2Unitary (P x) p = _
  rw [h₂]
  change _ * (if _ then bulkFourierL2Unitary x p else 0) = _
  rw [h₃]
  by_cases h : bulkEnergy y₀ p < 2
  · simp only [if_pos h, ← Complex.exp_add]
    congr 1
    ring
  · simp [h]

theorem bulk_actual_finite_evaluation_symbol (y₀ u v : ℝ) (E : BulkL2)
    (hE : Tendsto (fun n => bulkFiniteEval n y₀ u v) atTop (𝓝 E)) :
    bulkFourierL2Unitary E =ᵐ[volume] bulkEvalSymbol y₀ u v := by
  let δ := fun n : ℕ => (bulkN n)⁻¹
  have hδ (n) : 0 < δ n := inv_pos.mpr (bulkN_pos n)
  let A := fun n => bulkGaussianEvalLimit y₀ u v (δ n) (hδ n)
  have hb : ∀ n : ℕ, ‖A n-E‖ ≤ bulkEvalSmoothingBound u (δ n) := by
    intro n
    rw [norm_sub_rev]
    have h := (hE.sub (bulkGaussianEvalAvg_tendsto y₀ u v (δ n) (hδ n))).norm
    exact le_of_tendsto h (Eventually.of_forall fun k => bulkEval_near_gaussian k y₀ u v (δ n) (hδ n))
  have htδ : Tendsto δ atTop (𝓝 0) := by
    unfold δ bulkN
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha : Tendsto A atTop (𝓝 E) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    unfold bulkEvalSmoothingBound
    simpa using ((htδ.sqrt.mul_const bulkGaussianMoment).const_mul (2*Real.exp (|u| * Real.sqrt 2)))
  let F := bulkFourierL2Unitary
  have hFF : Tendsto (fun n => F (A n)) atTop (𝓝 (F E)) := (F.continuous.tendsto _).comp ha
  obtain ⟨sub, hsub, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hFF).exists_seq_tendsto_ae
  have hforms : ∀ᵐ p ∂(volume : Measure ℝ), ∀ n : ℕ, F (A n) p =
    Complex.exp (-(π:ℂ)*(δ n*p)^2)*bulkEvalSymbol y₀ u v p :=
    ae_all_iff.2 (fun n => bulkGaussianEvalLimit_fourier y₀ u v (δ n) (hδ n))
  filter_upwards [hAE,hforms] with p h₁ h₂
  have hc : Tendsto (fun n => (δ n:ℂ)*p) atTop (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto _).comp htδ).mul_const (p:ℂ))
  have hh : Tendsto (fun n => Complex.exp (-(π:ℂ)*(δ n*p)^2)*bulkEvalSymbol y₀ u v p)
      atTop (𝓝 (bulkEvalSymbol y₀ u v p)) := by
    simpa using (((Complex.continuous_exp.tendsto _).comp ((hc.pow 2).const_mul (-(π:ℂ)))).mul_const
      (bulkEvalSymbol y₀ u v p))
  have hl : Tendsto (fun n => F (A (sub n)) p) atTop (𝓝 (bulkEvalSymbol y₀ u v p)) := by
    simp_rw [h₂]
    exact hh.comp hsub.tendsto_atTop
  exact tendsto_nhds_unique h₁ hl

#print axioms bulk_actual_finite_evaluation_symbol
end
end GinibreWall
