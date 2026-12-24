import CriticalRange.ActualCriticalLogFactorial
import CriticalRange.ActualCenteredMaximalTransfer
import CriticalRange.ActualCompactRangeLower

/-! Join the critical original-process finite-law bounds to the
literal diameter-gauge positivity theorem on a fixed compact parameter
set of positive Lebesgue measure. The only lower-bound classical
inputs are scalar finite Pitt SLND and centered weak (1,1) maximal
control, with their precise statements. The previously known upper
measure bound is separate and is not used here. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace CriticalRange
noncomputable section

def literalCriticalCutoffSlope {N : ℕ} (J : Set (ParameterEuclidean N))
    (d : ℕ) (c : ℝ) (W : ℝ≥0∞) : ℝ≥0∞ :=
  (actualBallMaximalTransferConstant d*((16:ℝ≥0∞)*W))*literalCriticalSmoothSlope J d c

theorem literal_critical_cutoff_slope_pos_and_finite {N : ℕ} (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J≠0) (d : ℕ) {c : ℝ} (hc : 0<c)
    (W : ℝ≥0∞) (hW : 1≤W) (hWTop : W≠∞) :
    0<literalCriticalCutoffSlope J d c W ∧ literalCriticalCutoffSlope J d c W≠∞ := by
  let K := actualBallMaximalTransferConstant d
  have hK : 0<K := ENNReal.mul_pos (by positivity : (4:ℝ≥0∞)^d≠0)
    (critical_ball_volume_pos d (by norm_num)).ne'
  have hKTop : K≠∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (critical_ball_volume_ne_top d 1)
  have hW' : 0<W := zero_lt_one.trans_le hW
  obtain ⟨hS,hSTop⟩ := literal_critical_smooth_slope_pos_finite J hJ₀ d hc
  have h16 : (16:ℝ≥0∞)*W≠0 := (ENNReal.mul_pos (by norm_num) hW'.ne').ne'
  have h16Top : (16:ℝ≥0∞)*W≠∞ := ENNReal.mul_ne_top (by norm_num) hWTop
  exact ⟨ENNReal.mul_pos (ENNReal.mul_pos hK.ne' h16).ne' hS.ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hKTop h16Top) hSTop⟩

/-- The actual occupation-joint factorial moment at every real cutoff
at most one. No factorial input is supplied to this theorem. -/
theorem literal_critical_fbm_actual_cutoff_log_factorial {Ω : Type} [MeasurableSpace Ω]
    {d N : ℕ} (hN : 0<N) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J≠0)
    (hJt : (volume : Measure (ParameterEuclidean N)) J≠∞)
    (H c ε : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hc : 0<c) (hε : 0<ε) (hε₁ : ε≤1) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H c)
    (W : ℝ≥0∞) (hW : 1≤W) (hWeak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (m : ℕ) (hm : 0<m) :
    (∫⁻ p, (actualOccupationRationalCutoff (normalizedParameterVolume J) x d ε p)^m
        ∂occupationJointLaw P (normalizedParameterVolume J) x) ≤
      (m.factorial:ℝ≥0∞) *
        (literalCriticalCutoffSlope J d c W * ENNReal.ofReal (1+Real.log (1/ε)))^m := by
  let ν := normalizedParameterVolume J
  letI : IsProbabilityMeasure ν := normalizedParameterVolume_probability J hJ₀ hJt
  let f : Ω × CriticalSpatial d → ℝ≥0∞ := fun p =>
    actualBallSmoothedDensity d (occupationOf ν x p.1) ε p.2
  let K := actualBallMaximalTransferConstant d*((16:ℝ≥0∞)*W)
  have hf : Measurable f := by
    simp only [f,actual_ball_smoothed_mass_ratio,← Metric.emetric_ball]
    exact (measurable_occupation_ball ν hx _).div measurable_const
  let F : Ω × CriticalSpatial d → ℝ≥0∞ := fun p =>
    (actualOccupationRationalCutoff ν x d ε p)^m
  have hF : Measurable F := (actual_occupation_rational_cutoff_measurable ν x hx d ε).pow_const m
  have hcut (ω : Ω) (y : CriticalSpatial d) :
      actualOccupationRationalCutoff ν x d ε (ω,y) =
        actualMeasureRationalCutoff d (occupationOf ν x ω) ε y := by
    simp only [actualOccupationRationalCutoff,actualMeasureRationalCutoff,Metric.emetric_ball]
  have hnorm (ω : Ω) : IsProbabilityMeasure (occupationOf ν x ω) :=
    Measure.isProbabilityMeasure_map (hx.comp measurable_prodMk_left).aemeasurable
  have hmPoint (ω : Ω) :
      (∫⁻ y, F (ω,y) ∂occupationOf ν x ω) ≤ K^m*∫⁻ z, (f (ω,z))^(m+1) ∂volume := by
    letI := hnorm ω
    simp only [F,hcut]
    exact actual_cutoff_power_le_smoothed_power d (occupationOf ν x ω) hε W hW hWeak m hm
  have hSm := literal_critical_fbm_actual_smoothed_log_factorial hN P x hx J hJ₀ hJt
    H c ε law hH hc hε hε₁ hcrit hpitt m
  calc
    _ = ∫⁻ ω, ∫⁻ y, F (ω,y) ∂occupationOf ν x ω ∂P := lintegral_occupationJointLaw P ν hx F hF
    _ ≤ ∫⁻ ω, K^m*(∫⁻ z, (f (ω,z))^(m+1) ∂volume) ∂P := lintegral_mono hmPoint
    _ = K^m * ∫⁻ ω, ∫⁻ z, (f (ω,z))^(m+1) ∂volume ∂P :=
      lintegral_const_mul _ (hf.pow_const (m+1)).lintegral_prod_right'
    _ ≤ K^m * ((m.factorial:ℝ≥0∞)*
        (literalCriticalSmoothSlope J d c*ENNReal.ofReal (1+Real.log (1/ε)))^m) :=
      mul_le_mul_left' hSm _
    _ = _ := by
      let S : ℝ≥0∞ := literalCriticalSmoothSlope J d c
      let L : ℝ≥0∞ := ENNReal.ofReal (1+Real.log (1/ε))
      change K^m*((m.factorial:ℝ≥0∞)*(S*L)^m) =
        (m.factorial:ℝ≥0∞)*((K*S)*L)^m
      calc
        _ = (m.factorial:ℝ≥0∞)*(K^m*(S*L)^m) := mul_left_comm _ _ _
        _ = (m.factorial:ℝ≥0∞)*(K*(S*L))^m :=
          congrArg (fun a : ℝ≥0∞ => (m.factorial:ℝ≥0∞)*a) (mul_pow K (S*L) m).symm
        _ = _ :=
          congrArg (fun a : ℝ≥0∞ => (m.factorial:ℝ≥0∞)*a^m) (mul_assoc K S L).symm

/-- Literal critical lower theorem for the actual range in a fixed
compact positive-volume parameter set, hence in particular any fixed
nondegenerate compact parameter box. No moment, density or positivity
conclusion is a premise. -/
theorem literal_isotropic_critical_fbm_range_hausdorff_lower {Ω : Type} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0<d) (hN : 0<N) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcts : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hJpos : 0<(volume : Measure (ParameterEuclidean N)) J)
    (H c : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (_hH₁ : H<1) (hc : 0<c) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H c)
    (W : ℝ≥0∞) (hW : 1≤W) (hWTop : W≠∞) (hWeak : ClassicalCenteredHardyLittlewoodWeakOneOne d W) :
    ∃ b : ℝ, 0<b ∧ ∀ᵐ ω ∂P,
      ENNReal.ofReal b ≤ criticalDiameterMeasure d ((fun t => x (ω,t)) '' J) := by
  let ν := normalizedParameterVolume J
  have hJt : (volume : Measure (ParameterEuclidean N)) J≠∞ := hJ.measure_lt_top.ne
  letI : IsProbabilityMeasure ν := normalizedParameterVolume_probability J hJpos.ne' hJt
  have hν : ν J=1 := by
    change ((volume J)⁻¹ • (volume : Measure (ParameterEuclidean N)).restrict J) J=1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hJ.isClosed.measurableSet,inter_self]
    exact ENNReal.inv_mul_cancel hJpos.ne' hJt
  let C := literalCriticalCutoffSlope J d c W
  obtain ⟨hC,hCTop⟩ := literal_critical_cutoff_slope_pos_and_finite J hJpos.ne' d hc W hW hWTop
  apply actual_compact_range_positive_of_cutoff_moments J hJ P ν hν x hx hcts d hd C.toReal
    (ENNReal.toReal_pos hC.ne' hCTop)
  intro n m hm
  let ε := criticalSparseRadius (n+1)
  have hε₀ : 0<ε := critical_sparse_radius_pos _
  have hε₁ : ε≤1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (Real.exp_pos _).le)
  have hlog : Real.log (1/ε) = Real.exp ((n:ℝ)+3) := by
    unfold ε criticalSparseRadius
    rw [one_div,Real.log_inv,Real.log_exp,neg_neg,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have hmom := literal_critical_fbm_actual_cutoff_log_factorial hN P x hx J hJpos.ne' hJt
    H c ε law hH hc hε₀ hε₁ hcrit hpitt W hW hWeak m hm
  have hCeq : ENNReal.ofReal (criticalSparseMomentBudget C.toReal n) =
      C*ENNReal.ofReal (1+Real.log (1/ε)) := by
    rw [criticalSparseMomentBudget,hlog,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hCTop]
  simpa only [hCeq] using hmom

end
end CriticalRange
