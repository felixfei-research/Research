import CriticalRange.ActualJointOrderedAnchor
import CriticalRange.ActualSmoothedOccupationMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compose the real critical capped-power row with the actual ordered
Gaussian event. The ball-volume power cancels the epsilon power
exactly, giving the critical logarithmic factorial bound for the true
smoothed occupation. This is before the centered maximal transfer. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

def literalCriticalKernelBase (d : ℕ) (c : ℝ) : ℝ :=
  (4/Real.sqrt (2*Real.pi*c))^d

def literalCriticalKernelRowLogSlope (d : ℕ) (c : ℝ) : ℝ :=
  1+(|Real.log (literalCriticalKernelBase d c)|+d)/Real.log 2

def literalCriticalParameterRowSlope {N : ℕ} (J : Set (ParameterEuclidean N))
    (d : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (literalCriticalKernelBase d c) *
    (parameterVolumeBallConstant J +
      ENNReal.ofReal (literalCriticalKernelRowLogSlope d c) *
        (parameterVolumeBallConstant J * ENNReal.ofReal ((2:ℝ)^N)) + 1)

def literalCriticalSmoothSlope {N : ℕ} (J : Set (ParameterEuclidean N)) (d : ℕ) (c : ℝ) :
    ℝ≥0∞ :=
  (criticalBallVolume d 1)⁻¹ * literalCriticalParameterRowSlope J d c

theorem literal_critical_kernel_base_pos (d : ℕ) {c : ℝ} (hc : 0<c) :
    0<literalCriticalKernelBase d c := by
  unfold literalCriticalKernelBase
  have hs : 0<Real.sqrt (2*Real.pi*c) := Real.sqrt_pos.2 (by positivity)
  exact pow_pos (div_pos (by norm_num) hs) _

theorem literal_critical_smooth_slope_pos_finite {N : ℕ} (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J ≠ 0)
    (d : ℕ) {c : ℝ} (hc : 0<c) :
    0<literalCriticalSmoothSlope J d c ∧ literalCriticalSmoothSlope J d c ≠ ∞ := by
  have hV : parameterVolumeBallConstant J ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hJ₀) measure_ball_ne_top
  have hK : 0<ENNReal.ofReal (literalCriticalKernelBase d c) :=
    ENNReal.ofReal_pos.mpr (literal_critical_kernel_base_pos d hc)
  have hD : 0<(criticalBallVolume d 1)⁻¹ :=
    pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (critical_ball_volume_ne_top d 1))
  have hR : 0<literalCriticalParameterRowSlope J d c := by
    unfold literalCriticalParameterRowSlope
    exact ENNReal.mul_pos hK.ne' (pos_iff_ne_zero.mp
      (zero_lt_one.trans_le (le_add_of_nonneg_left (zero_le _))))
  have hRc : literalCriticalParameterRowSlope J d c ≠ ∞ := by
    unfold literalCriticalParameterRowSlope
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hV,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top)⟩,by norm_num⟩)
  exact ⟨ENNReal.mul_pos hD.ne' hR.ne',ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (critical_ball_volume_pos d (by norm_num)).ne') hRc⟩

private theorem literal_critical_root_and_log
    (d N : ℕ) (hN : 0<N) (β ε : ℝ) (hβ : 0<β) (hε : 0<ε) (hε₁ : ε≤1)
    (hlam : β*ε^d ≤ 1) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ δ^N=β*ε^d ∧
      Real.log (1/δ)/Real.log 2+1 ≤ (1+(|Real.log β|+d)/Real.log 2)*(1+Real.log (1/ε)) := by
  let lam : ℝ := β*ε^d
  let δ : ℝ := lam^(1/(N:ℝ))
  let L := Real.log (1/ε)
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hlam₀ : 0<lam := mul_pos hβ (pow_pos hε _)
  have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ hε).2 (by simpa only [one_mul] using hε₁))
  have h₂ : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hδ₀ : 0<δ := Real.rpow_pos_of_pos hlam₀ _
  have hδ₁ : δ≤1 := Real.rpow_le_one hlam₀.le hlam (one_div_nonneg.mpr hN'.le)
  have hδpow : δ^N=lam := by
    change (lam^(1/(N:ℝ)))^N=lam
    rw [← Real.rpow_natCast,← Real.rpow_mul hlam₀.le,div_mul_cancel₀ _ hN'.ne',Real.rpow_one]
  have hδlog : Real.log (1/δ) = (-Real.log β+(d:ℝ)*L)/(N:ℝ) := by
    rw [one_div,Real.log_inv]
    change -Real.log (lam^(1/(N:ℝ))) = _
    rw [Real.log_rpow hlam₀ (1/(N:ℝ))]
    change -(1/(N:ℝ)*Real.log (β*ε^d)) = _
    rw [Real.log_mul hβ.ne' (pow_ne_zero d hε.ne'),Real.log_pow]
    have hL' : L = -Real.log ε := by
      dsimp only [L]
      rw [one_div,Real.log_inv]
    rw [hL']
    ring
  have h₁ : Real.log (1/δ) ≤ |Real.log β|+(d:ℝ)*L := by
    rw [hδlog]
    have he : -Real.log β+(d:ℝ)*L ≤ |Real.log β|+(d:ℝ)*L :=
      add_le_add_right (neg_le_abs _) _
    have hn : 0≤|Real.log β|+(d:ℝ)*L := by positivity
    exact (div_le_div_of_nonneg_right he hN'.le).trans (div_le_self hn hN₁)
  have h₂' : |Real.log β|+(d:ℝ)*L ≤ (|Real.log β|+d)*(1+L) := by
    nlinarith only [abs_nonneg (Real.log β),Nat.cast_nonneg (α:=ℝ) d,hL,
      mul_nonneg (abs_nonneg (Real.log β)) hL]
  refine ⟨δ,hδ₀,hδ₁,hδpow,?_⟩
  calc
    _ ≤ ((|Real.log β|+d)*(1+L))/Real.log 2+1 :=
      add_le_add_right (div_le_div_of_nonneg_right (h₁.trans h₂') h₂.le) _
    _ ≤ ((|Real.log β|+d)*(1+L))/Real.log 2+(1+L) :=
      add_le_add_left (by linarith only [hL]) _
    _ = _ := by change _ = (1+(|Real.log β|+d)/Real.log 2)*(1+L); ring

theorem literal_critical_process_parameter_row {N : ℕ} (hN : 0<N)
    (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J ≠ 0)
    (hJt : (volume : Measure (ParameterEuclidean N)) J ≠ ∞)
    (d : ℕ) (c ε : ℝ) (hc : 0<c) (hε : 0<ε) (hε₁ : ε≤1)
    (y : ParameterEuclidean N) :
    (∫⁻ t, criticalSmallBallKernel N (literalCriticalKernelCoefficient d c ε) y t
      ∂normalizedParameterVolume J) ≤
      literalCriticalParameterRowSlope J d c * ENNReal.ofReal (ε^d*(1+Real.log (1/ε))) := by
  let ν := normalizedParameterVolume J
  letI : IsProbabilityMeasure ν := normalizedParameterVolume_probability J hJ₀ hJt
  let β := literalCriticalKernelBase d c
  let lam := β*ε^d
  let V := parameterVolumeBallConstant J
  let L := 1+Real.log (1/ε)
  let B := literalCriticalKernelRowLogSlope d c
  have hβ : 0<β := literal_critical_kernel_base_pos d hc
  have hlam₀ : 0<lam := mul_pos hβ (pow_pos hε _)
  have hlog : 0≤Real.log (1/ε) := Real.log_nonneg ((le_div_iff₀ hε).2 (by simpa only [one_mul] using hε₁))
  have hL : 1≤L := by dsimp only [L]; linarith only [hlog]
  have hLe : (1:ℝ≥0∞)≤ENNReal.ofReal L := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hL
  have hB : 0≤B := by
    have h₂ : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    unfold B literalCriticalKernelRowLogSlope
    positivity
  have hlamsplit : ENNReal.ofReal lam = ENNReal.ofReal β * ENNReal.ofReal (ε^d) :=
    ENNReal.ofReal_mul hβ.le
  have hLsplit : ENNReal.ofReal (ε^d*L) = ENNReal.ofReal (ε^d)*ENNReal.ofReal L :=
    ENNReal.ofReal_mul (pow_nonneg hε.le _)
  change (∫⁻ t, criticalSmallBallKernel N lam y t ∂ν) ≤
    (ENNReal.ofReal β * (V+ENNReal.ofReal B*(V*ENNReal.ofReal ((2:ℝ)^N))+1)) *
      ENNReal.ofReal (ε^d*L)
  rw [hLsplit]
  by_cases hlam : lam≤1
  · obtain ⟨δ,hδ,hδ₁,hδp,hδlog⟩ := literal_critical_root_and_log d N hN β ε hβ hε hε₁ hlam
    have hr := critical_normalized_volume_row J hJ₀ hJt δ hδ hδ₁ y
    rw [hδp] at hr
    change (∫⁻ t, criticalSmallBallKernel N lam y t ∂ν) ≤
      V*ENNReal.ofReal lam + ENNReal.ofReal (Real.log (1/δ)/Real.log 2+1)*
        (V*ENNReal.ofReal ((2:ℝ)^N*lam)) + ENNReal.ofReal lam at hr
    have h₂lam : ENNReal.ofReal ((2:ℝ)^N*lam) = ENNReal.ofReal ((2:ℝ)^N)*ENNReal.ofReal lam :=
      ENNReal.ofReal_mul (by positivity)
    have hW : ENNReal.ofReal (Real.log (1/δ)/Real.log 2+1) ≤ ENNReal.ofReal B * ENNReal.ofReal L :=
      (ENNReal.ofReal_le_ofReal hδlog).trans_eq (ENNReal.ofReal_mul hB)
    calc
      _ ≤ _ := hr
      _ ≤ V*ENNReal.ofReal lam*ENNReal.ofReal L +
          (ENNReal.ofReal B*ENNReal.ofReal L)*(V*(ENNReal.ofReal ((2:ℝ)^N)*ENNReal.ofReal lam)) +
          ENNReal.ofReal lam*ENNReal.ofReal L := by
        rw [h₂lam]
        apply add_le_add
        · exact add_le_add ((mul_one _).symm.le.trans (mul_le_mul_left' hLe _))
            (mul_le_mul_right' hW _)
        · exact (mul_one _).symm.le.trans (mul_le_mul_left' hLe _)
      _ = _ := by rw [hlamsplit]; ring
  · have hcap (t : ParameterEuclidean N) : criticalSmallBallKernel N lam y t ≤ 1 := by
      unfold criticalSmallBallKernel
      split_ifs
      · exact le_rfl
      · simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (min_le_left (1:ℝ) (lam/(dist t y)^N))
    have hlam₁ : (1:ℝ≥0∞)≤ENNReal.ofReal lam := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_of_not_ge hlam)
    calc
      _ ≤ 1 := (lintegral_mono hcap).trans_eq (by simp)
      _ ≤ ENNReal.ofReal lam := hlam₁
      _ ≤ ENNReal.ofReal lam*(V+ENNReal.ofReal B*(V*ENNReal.ofReal ((2:ℝ)^N))+1) *
          ENNReal.ofReal L := by
        have hh : (1:ℝ≥0∞)≤V+ENNReal.ofReal B*(V*ENNReal.ofReal ((2:ℝ)^N))+1 := by
          exact le_add_of_nonneg_left (zero_le _)
        exact ((mul_one _).symm.le.trans (mul_le_mul_left' hh _)).trans
          ((mul_one _).symm.le.trans (mul_le_mul_left' hLe _))
      _ = _ := by rw [hlamsplit]; ac_rfl

theorem literal_critical_fbm_actual_smoothed_log_factorial {Ω : Type} [MeasurableSpace Ω]
    {d N : ℕ} (hN : 0<N) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J ≠ 0)
    (hJt : (volume : Measure (ParameterEuclidean N)) J ≠ ∞)
    (H c ε : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hc : 0<c) (hε : 0<ε) (hε₁ : ε≤1) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H c) (m : ℕ) :
    (∫⁻ ω, ∫⁻ z, (actualBallSmoothedDensity d (occupationOf (normalizedParameterVolume J) x ω) ε z)^(m+1)
        ∂volume ∂P) ≤
      (m.factorial:ℝ≥0∞)*
        (literalCriticalSmoothSlope J d c * ENNReal.ofReal (1+Real.log (1/ε)))^m := by
  let ν := normalizedParameterVolume J
  letI : IsProbabilityMeasure ν := normalizedParameterVolume_probability J hJ₀ hJt
  let q : ParameterEuclidean N → ParameterEuclidean N → ℝ≥0∞ :=
    criticalSmallBallKernel N (literalCriticalKernelCoefficient d c ε)
  let A := literalCriticalParameterRowSlope J d c*ENNReal.ofReal (ε^d*(1+Real.log (1/ε)))
  have hrow (a : ParameterEuclidean N) : (∫⁻ t, q a t ∂ν) ≤ A :=
    literal_critical_process_parameter_row hN J hJ₀ hJt d c ε hc hε hε₁ a
  have hprob (a : ParameterEuclidean N) (t : Fin m → ParameterEuclidean N) :
      P (actualAnchorBallEvent x a t (2*ε)) ≤ orderedEnvelope q m [a] t := by
    have hsubset : actualAnchorBallEvent x a t (2*ε) ⊆
        {ω : Ω | ∀ i : Fin m, dist (x (ω,t i)) (x (ω,a)) ≤ 2*ε} := by
      intro ω hω
      change ∀ i : Fin m, dist (x (ω,t i)) (x (ω,a)) < 2*ε at hω
      change ∀ i : Fin m, dist (x (ω,t i)) (x (ω,a)) ≤ 2*ε
      exact fun i => (hω i).le
    exact (measure_mono (μ := P) hsubset).trans
      (literal_fbm_critical_actual_ordered_probability P x hx H c ε law hH hc hε.le hcrit hpitt a m t)
  have hM := actual_smoothed_factorial_from_ordered_anchor_event P ν x hx hε m q
    (criticalSmallBallKernel_measurable N (literalCriticalKernelCoefficient d c ε)) A hrow hprob
  have hp₀ : ENNReal.ofReal (ε^d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε _)).ne'
  have hpTop : ENNReal.ofReal (ε^d) ≠ ∞ := ENNReal.ofReal_ne_top
  have hv₀ : criticalBallVolume d 1 ≠ 0 := (critical_ball_volume_pos d (by norm_num)).ne'
  have hvTop : criticalBallVolume d 1 ≠ ∞ := critical_ball_volume_ne_top d 1
  have hvol : criticalBallVolume d ε = ENNReal.ofReal (ε^d)*criticalBallVolume d 1 :=
    critical_ball_volume_scale d (0 : CriticalSpatial d) hε
  have hnorm : (criticalBallVolume d ε)⁻¹ * A =
      literalCriticalSmoothSlope J d c * ENNReal.ofReal (1+Real.log (1/ε)) := by
    dsimp only [A,literalCriticalSmoothSlope]
    rw [hvol,ENNReal.mul_inv (Or.inl hp₀) (Or.inl hpTop),
      ENNReal.ofReal_mul (pow_nonneg hε.le _)]
    calc
      _ = ((ENNReal.ofReal (ε^d))⁻¹ * ENNReal.ofReal (ε^d)) *
          ((criticalBallVolume d 1)⁻¹ * literalCriticalParameterRowSlope J d c *
            ENNReal.ofReal (1+Real.log (1/ε))) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hp₀ hpTop,one_mul]
  rw [hnorm] at hM
  exact hM

end
end CriticalRange
