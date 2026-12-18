import GinibreBulkFiniteEvaluation

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal InnerProductSpace Topology Real Interval

namespace GinibreWall

lemma bulkSchwartz_interval_Cauchy (g : 𝓢(ℝ, ℂ)) (v w : ℝ) (hvw : v ≤ w) :
    (∫ x in Ioc v w, ‖g x‖) ≤ ‖bulkSchwartzLp g‖ * Real.sqrt (w-v) := by
  let μ := volume.restrict (Ioc v w)
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  letI := hμ
  have hg : MemLp (fun x => ‖g x‖) 2 volume :=
    (g.memLp 2 volume).norm
  have hs : MemLp (fun x => ‖g x‖) (ENNReal.ofReal (2:ℝ)) μ := by
    norm_num
    exact hg.mono_measure Measure.restrict_le_self
  have ho : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) μ := memLp_const _
  have hh : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg hh
    (Filter.Eventually.of_forall fun x => norm_nonneg (g x))
    (Filter.Eventually.of_forall fun _ => (zero_le_one : (0:ℝ) ≤ 1)) hs ho
  have heg : Integrable (fun x => ‖g x‖ ^ 2) volume := by
    have h := L2.integrable_inner (𝕜 := ℂ) (bulkSchwartzLp g) (bulkSchwartzLp g)
    apply h.re.congr
    filter_upwards [SchwartzMap.coeFn_toLp g 2 volume] with x hx
    change bulkSchwartzLp g x = g x at hx
    simp only [hx]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (g x)).symm
  have hnorm : (∫ x : ℝ, ‖g x‖^2) = ‖bulkSchwartzLp g‖^2 := by
    rw [bulkL2_normSq_integral]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp g 2 volume] with x hx
    change bulkSchwartzLp g x = g x at hx
    rw [hx]
  have hsq : (∫ x in Ioc v w, ‖g x‖^2) ≤ (∫ x : ℝ, ‖g x‖^2) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_mono (heg.indicator measurableSet_Ioc) heg
    intro x
    exact indicator_le_self' (fun _ _ => sq_nonneg _) _
  have hon : (∫ _x : ℝ, (1:ℝ) ∂μ) = w-v := by
    simp [μ,Measure.real,Real.volume_Ioc,hvw]
  simp only [mul_one,Real.rpow_two,one_pow,← Real.sqrt_eq_rpow] at he
  rw [hon] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg (bulkSchwartzLp g))]
  rw [← hnorm]
  exact Real.sqrt_le_sqrt hsq

theorem bulkSchwartz_sqrt_modulus_of_L2_deriv (g : 𝓢(ℝ, ℂ)) (v w : ℝ) :
    ‖g w - g v‖ ≤ ‖bulkSchwartzLp (bulkD g)‖ * Real.sqrt |w-v| := by
  wlog hvw : v ≤ w generalizing v w
  · rw [norm_sub_rev, abs_sub_comm]
    exact this w v (le_of_not_ge hvw)
  rw [abs_of_nonneg (sub_nonneg.mpr hvw)]
  have hFTC : (∫ x in v..w, bulkD g x) = g w - g v := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      rw [bulkD_apply]
      exact (g.differentiable x).hasDerivAt
    · exact (bulkD g).continuous.intervalIntegrable v w
  rw [← hFTC,intervalIntegral.integral_of_le hvw]
  exact (norm_integral_le_integral_norm _).trans (bulkSchwartz_interval_Cauchy (bulkD g) v w hvw)

theorem bulkFiniteSchwartz_modulus (n : ℕ) (y₀ v w : ℝ) (f : BulkL2) :
    ‖bulkFiniteSchwartz n y₀ f w - bulkFiniteSchwartz n y₀ f v‖ ≤
      2*‖bulkPN n y₀ (bulkBandThreshold 2) f‖ * Real.sqrt |w-v| := by
  refine (bulkSchwartz_sqrt_modulus_of_L2_deriv _ _ _).trans ?_
  rw [← bulkFiniteSchwartz_toLp]
  exact mul_le_mul_of_nonneg_right (bulkFiniteDerivativeCore _ _ _) (Real.sqrt_nonneg _)

#print axioms bulkFiniteSchwartz_modulus

end GinibreWall
