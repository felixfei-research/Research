import IwaniecActualTransverseFields

/-! Dominated convergence for the actual normalized transverse
fields P+L⁻¹Q on their common fixed compact support. This is the
power-integral version of the manuscript's vanishing Lp error. -/
set_option maxHeartbeats 2700000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {Z E : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
variable (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]

theorem actual_compact_field_norm_bound (K : Set Z) (hK : IsCompact K)
    (F : Z→E) (hF : Continuous F) (hz : ∀ z,z∉K→F z=0) :
    ∃ C≥0,∀ z,‖F z‖≤C := by
  obtain ⟨M,hM⟩ := (hK.image hF).isBounded.exists_norm_le
  refine ⟨max M 0,le_max_right _ _,fun z=>?_⟩
  by_cases hz' : z∈K
  · exact (hM _ (mem_image_of_mem _ hz')).trans (le_max_left _ _)
  · rw [hz z hz',norm_zero]
    exact le_max_right _ _

theorem actual_compact_linear_perturbation_power_limit (K : Set Z) (hK : IsCompact K)
    (P Q : Z→E) (hP : Continuous P) (hQ : Continuous Q)
    (hzP : ∀ z,z∉K→P z=0) (hzQ : ∀ z,z∉K→Q z=0) (p : ℝ) (hp : 0<p) :
    Tendsto (fun L : ℝ=>∫ z,‖P z+L⁻¹ • Q z‖^p ∂μ) atTop
      (𝓝 (∫ z,‖P z‖^p ∂μ)) := by
  obtain ⟨C,hC,hPC⟩ := actual_compact_field_norm_bound K hK P hP hzP
  obtain ⟨D,hD,hQC⟩ := actual_compact_field_norm_bound K hK Q hQ hzQ
  let dom : Z→ℝ := K.indicator (fun _=>(C+D)^p)
  have hDom : Integrable dom μ := (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_ne_top)
  have hM (L : ℝ) : AEStronglyMeasurable (fun z=>‖P z+L⁻¹ • Q z‖^p) μ :=
    ((hP.add (continuous_const.smul hQ)).norm.rpow_const (fun _=>Or.inr hp.le)).aestronglyMeasurable
  have hB (L : ℝ) (hL : 1≤L) (z : Z) : ‖‖P z+L⁻¹ • Q z‖^p‖≤dom z := by
    by_cases hz : z∈K
    · have hL0 : 0<L := by linarith
      have hInv : |L⁻¹|≤1 := by rw [abs_of_nonneg (inv_nonneg.mpr hL0.le),inv_le_one₀ hL0]; exact hL
      have hT : ‖P z+L⁻¹ • Q z‖≤C+D := by
        calc
          _ ≤ ‖P z‖+‖L⁻¹ • Q z‖ := norm_add_le _ _
          _ ≤ C+D := by
            rw [norm_smul,Real.norm_eq_abs]
            exact add_le_add (hPC z) ((mul_le_mul hInv (hQC z) (norm_nonneg _) (by norm_num)).trans_eq (one_mul D))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),(show dom z=(C+D)^p by simp [dom,hz])]
      exact Real.rpow_le_rpow (norm_nonneg _) hT hp.le
    · simp [hzP z hz,hzQ z hz,dom,hz,Real.zero_rpow hp.ne']
  have hLim (z : Z) : Tendsto (fun L : ℝ=>‖P z+L⁻¹ • Q z‖^p) atTop (𝓝 (‖P z‖^p)) := by
    have hInv : Tendsto (fun L : ℝ=>L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hT : Tendsto (fun L : ℝ=>P z+L⁻¹ • Q z) atTop (𝓝 (P z)) := by
      have hQlim : Tendsto (fun L : ℝ=>L⁻¹ • Q z) atTop (𝓝 (0:E)) := by
        simpa only [zero_smul] using hInv.smul (tendsto_const_nhds : Tendsto (fun _ : ℝ=>Q z) atTop (𝓝 (Q z)))
      simpa only [add_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>P z) atTop (𝓝 (P z))).add hQlim
    exact ((Real.continuous_rpow_const hp.le).tendsto _).comp hT.norm
  exact tendsto_integral_filter_of_dominated_convergence dom (Eventually.of_forall hM)
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL; exact ae_of_all _ (hB L hL)) hDom (ae_of_all _ hLim)

#print axioms IwaniecMartin.actual_compact_field_norm_bound
#print axioms IwaniecMartin.actual_compact_linear_perturbation_power_limit
end IwaniecMartin
