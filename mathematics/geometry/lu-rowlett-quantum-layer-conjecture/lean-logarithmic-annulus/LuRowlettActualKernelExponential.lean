import LuRowlettActualKernelMajorant

open Set Real MeasureTheory ENNReal Filter
noncomputable section
namespace LuRowlettLogPotential

theorem expAbsLogLe (r:ℝ) (hr:0≤r) (h6:r≤6) :
    Real.exp |Real.log r|≤6+r⁻¹ := by
  rcases eq_or_lt_of_le hr with hz|hpos
  · subst r; norm_num
  by_cases h1:1≤r
  · rw [abs_of_nonneg (Real.log_nonneg h1),Real.exp_log hpos]
    linarith only [h6,inv_nonneg.mpr hpos.le]
  · rw [abs_of_nonpos (Real.log_neg hpos (lt_of_not_ge h1)).le,←Real.log_inv,Real.exp_log (inv_pos.mpr hpos)]
    linarith

theorem nearKernelExpPointwise (α:ℝ) (hα:0≤α) (hα1:α≤1) (w η:ℂ)
    (hw:w∈annulus) (hη:η∈etaBall) :
    Real.exp (α*|nearKernel w η|)≤4*radialMajorant (w-η) := by
  have hη':‖η‖≤4:=by simpa [etaBall,Metric.mem_closedBall,dist_zero_right] using hη
  have h6:‖w-η‖≤6:=(norm_sub_le _ _).trans (by linarith only [hw.2,hη'])
  have hmax:1≤max 1 ‖η‖:=le_max_left _ _
  have hmax4:max 1 ‖η‖≤4:=max_le (by norm_num) hη'
  have hlog:0≤Real.log (max 1 ‖η‖):=Real.log_nonneg hmax
  have hpos:0<max 1 ‖η‖:=by linarith
  have habs:|nearKernel w η|≤|Real.log ‖w-η‖|+Real.log (max 1 ‖η‖) := by
    unfold nearKernel
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg hlog])
  calc
    _ ≤ Real.exp |nearKernel w η|:=Real.exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) hα1)
    _ ≤ Real.exp (|Real.log ‖w-η‖|+Real.log (max 1 ‖η‖)):=Real.exp_le_exp.mpr habs
    _ = Real.exp |Real.log ‖w-η‖| *(max 1 ‖η‖):=by rw [Real.exp_add,Real.exp_log hpos]
    _ ≤ radialMajorant (w-η)*4 :=mul_le_mul (expAbsLogLe _ (norm_nonneg _) h6) hmax4 (by positivity) (radialMajorantNonneg _)
    _ = _ := by ring

theorem nearKernelMeasurable : Measurable (fun p : ℂ × ℂ => nearKernel p.1 p.2) := by
  unfold nearKernel
  exact (Real.measurable_log.comp ((measurable_fst.sub measurable_snd).norm)).sub
    (Real.measurable_log.comp (measurable_const.max measurable_snd.norm))

theorem nearKernelExpMeasurable (α:ℝ) : Measurable (fun p : ℂ × ℂ => Real.exp (α*|nearKernel p.1 p.2|)) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_abs.measurable.comp nearKernelMeasurable))

def kernelIntegralBound := (4*majorantIntegral).toReal

theorem kernelIntegralBoundNonneg : 0≤kernelIntegralBound := ENNReal.toReal_nonneg

theorem nearKernelExpLIntegral (α:ℝ) (hα:0≤α) (hα1:α≤1) (η:ℂ) (hη:η∈etaBall) :
    (∫⁻ w in annulus,ENNReal.ofReal (Real.exp (α*|nearKernel w η|)))≤4*majorantIntegral := by
  calc
    _ ≤ ∫⁻ w in annulus,(4:ENNReal)*ENNReal.ofReal (radialMajorant (w-η)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
      rw [show (4:ENNReal)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      exact ENNReal.ofReal_le_ofReal (nearKernelExpPointwise α hα hα1 w η hw hη)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _ := mul_le_mul_left' (translatedKernelIntegralBound η hη) _

theorem nearKernelExpIntegrable (α:ℝ) (hα:0≤α) (hα1:α≤1) (η:ℂ) (hη:η∈etaBall) :
    IntegrableOn (fun w=>Real.exp (α*|nearKernel w η|)) annulus volume := by
  refine ⟨(nearKernelExpMeasurable α).comp (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact lt_of_le_of_lt (nearKernelExpLIntegral α hα hα1 η hη) (ENNReal.mul_lt_top (by norm_num) majorantIntegralFinite)

theorem nearKernelExpIntegralBound (α:ℝ) (hα:0≤α) (hα1:α≤1) (η:ℂ) (hη:η∈etaBall) :
    (∫ w in annulus,Real.exp (α*|nearKernel w η|))≤kernelIntegralBound := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun w=> (Real.exp_pos _).le)) (nearKernelExpIntegrable α hα hα1 η hη).aestronglyMeasurable]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) majorantIntegralFinite).ne (nearKernelExpLIntegral α hα hα1 η hη)

theorem nearKernelIntegrable (η:ℂ) (hη:η∈etaBall) : IntegrableOn (fun w=>nearKernel w η) annulus volume := by
  apply (nearKernelExpIntegrable 1 (by norm_num) le_rfl η hη).mono'
  · exact (nearKernelMeasurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,one_mul]
    linarith only [Real.add_one_le_exp |nearKernel w η|]

theorem nearKernelAbsIntegralBound (η:ℂ) (hη:η∈etaBall) :
    (∫ w in annulus,|nearKernel w η|)≤kernelIntegralBound := by
  apply le_trans (integral_mono_ae (nearKernelIntegrable η hη).abs (nearKernelExpIntegrable 1 (by norm_num) le_rfl η hη) ?_) (nearKernelExpIntegralBound 1 (by norm_num) le_rfl η hη)
  apply Filter.Eventually.of_forall
  intro w
  change |nearKernel w η|≤Real.exp (1*|nearKernel w η|)
  rw [one_mul]
  linarith only [Real.add_one_le_exp |nearKernel w η|]

#print axioms nearKernelExpPointwise
#print axioms nearKernelExpIntegrable
#print axioms nearKernelExpIntegralBound
#print axioms nearKernelAbsIntegralBound
end LuRowlettLogPotential
