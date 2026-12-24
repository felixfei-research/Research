import LiebActualPhysicalFibreL2

/-! Strong product convergence induces actual fibre L² strong convergence.
Measurability of the limiting fibre is derived from the measurable
approximants and their nonnegative integrated square errors. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

theorem actual_L2_error_tendstoInMeasure_without_limit_measurability
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (U : ℕ→X→H) (u : X→H)
    (hI : ∀ n,Integrable (fun x=>‖U n x-u x‖^2) μ)
    (hL : Tendsto (fun n=>∫ x,‖U n x-u x‖^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ U atTop u := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let e := ENNReal.ofReal (ε^2)
  have he0 : e≠0 := by simp [e,not_le.mpr (sq_pos_of_pos hε)]
  have heT : e≠⊤ := ENNReal.ofReal_ne_top
  have hBound (n) : μ {x | ε≤dist (U n x) (u x)} ≤
      ENNReal.ofReal (∫ x,‖U n x-u x‖^2 ∂μ)/e := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl heT)).mpr
    rw [mul_comm,ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ (fun x=>sq_nonneg _))]
    refine (mul_le_mul_left' (measure_mono ?_) e).trans
      (mul_meas_ge_le_lintegral₀ ((hI n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) e)
    intro x hx
    change ε≤dist (U n x) (u x) at hx
    rw [dist_eq_norm] at hx
    change ENNReal.ofReal (ε^2)≤ENNReal.ofReal (‖U n x-u x‖^2)
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hx,hε,norm_nonneg (U n x-u x)])
  have hLimit := ENNReal.Tendsto.div_const (b:=e) (ENNReal.tendsto_ofReal hL) (Or.inr he0)
  simp only [ENNReal.ofReal_zero,ENNReal.zero_div] at hLimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
    (fun _=>zero_le _) hBound

theorem actual_fibre_L2_strong_approximation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : ℕ→X×Y→ℝ) (g : X×Y→ℝ)
    (hf : ∀ n,MemLp (f n) 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hM : ∀ n,AEStronglyMeasurable (actualFibreL2 ν (f n)) μ)
    (hL : Tendsto (fun n=>∫ z,(f n z-g z)^2 ∂μ.prod ν) atTop (𝓝 0)) :
    MemLp (actualFibreL2 ν g) 2 μ ∧ (∀ n,MemLp (actualFibreL2 ν (f n)) 2 μ) ∧
    Tendsto (fun n=>∫ x,‖actualFibreL2 ν (f n) x-actualFibreL2 ν g x‖^2 ∂μ) atTop (𝓝 0) := by
  have hI (n) := (actual_fibre_L2_difference_square_integrable μ ν (f n) g (hf n) hg).1
  have hS : Tendsto (fun n=>∫ x,‖actualFibreL2 ν (f n) x-actualFibreL2 ν g x‖^2 ∂μ) atTop (𝓝 0) := by
    simp_rw [(actual_fibre_L2_difference_square_integrable μ ν (f _) g (hf _) hg).2]
    exact hL
  obtain ⟨ns,_,hAe⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability μ _ _ hI hS).exists_seq_tendsto_ae
  have hgM := aestronglyMeasurable_of_tendsto_ae atTop (fun n=>hM (ns n)) hAe
  refine ⟨(memLp_two_iff_integrable_sq_norm hgM).mpr (actual_fibre_L2_norm_square_integrable μ ν g hg).1,
    fun n=>(memLp_two_iff_integrable_sq_norm (hM n)).mpr (actual_fibre_L2_norm_square_integrable μ ν (f n) (hf n)).1,hS⟩

#print axioms actual_L2_error_tendstoInMeasure_without_limit_measurability
#print axioms actual_fibre_L2_strong_approximation
end LiebFiniteSpinSewing

