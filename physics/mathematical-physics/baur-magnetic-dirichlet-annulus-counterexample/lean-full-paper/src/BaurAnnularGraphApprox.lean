import BaurAnnularCutoffError
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_annular_error_memLp {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} (hf:Continuous f) (hc:HasCompactSupport f)
    (n:ℕ) (v:ℂ):MemLp (baurAnnularCutoffError l u n f v) 2 volume := by
  have H:=((baur_annular_cutoff_smooth (u:=u) hl (baur_puncture_time_pos n)).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))).continuous_fderiv le_rfl
  have H':Continuous (fun z:ℂ=>fderiv ℝ (baurAnnularCutoff l u (baurPunctureTime n)) z v):=
    H.clm_apply continuous_const
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp H')).mul hf).memLp_of_hasCompactSupport hc.mul_left

theorem baur_annular_error_L2 {l u:ℝ} (hl:0<l) {f:ℂ→ℂ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport f)
    (hs:∀ z,z∉actualAnnulus l u→f z=0) (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurAnnularCutoffError l u n f v)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hMb⟩ := baur_transition_deriv_bounded
  have hF(n:ℕ):MemLp (baurAnnularCutoffError l u n f v) 2 volume:=baur_annular_error_memLp hl hf.continuous hc n v
  have hZ:MemLp (0:ℂ→ℂ) 2 volume:=MemLp.zero
  have hz : baurPlaneToLp (0:ℂ→ℂ)=0 := by
    apply Lp.ext
    exact (baur_plane_ToLp_ae hZ).trans (Lp.coeFn_zero ℂ 2 volume).symm
  rw [←hz]
  apply baur_plane_Lp_tendsto_square hF hZ
  let C:=4*M*(K:ℝ)*‖v‖
  have hC:0≤C:=by dsimp [C];positivity
  have hI:Integrable ((tsupport f).indicator (fun _=>C^2)) :=
    (integrable_indicator_iff hc.isCompact.measurableSet).2 (integrableOn_const hc.isCompact.measure_lt_top.ne (by simp))
  have H:=MeasureTheory.tendsto_integral_of_dominated_convergence ((tsupport f).indicator (fun _=>C^2))
    (F:=fun n z=>‖baurAnnularCutoffError l u n f v z-0‖^2) (f:=fun _=>0)
    (fun n=>((hF n).sub hZ).aestronglyMeasurable.norm.pow 2) hI ?_ ?_
  · simpa using H
  · intro n
    apply ae_of_all _
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _),sub_zero]
    by_cases hz:z∈tsupport f
    · rw [indicator_of_mem hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (baur_annular_cutoff_error_bound hl hf hs hM hMb n v z) 2
    · rw [indicator_of_notMem hz]
      simp [baurAnnularCutoffError,image_eq_zero_of_notMem_tsupport hz]
  · apply ae_of_all _
    intro z
    by_cases hz:z∈actualAnnulus l u
    · apply tendsto_const_nhds.congr'
      filter_upwards [baur_annular_cutoff_eventually_deriv_zero hz] with n hn
      simp [baurAnnularCutoffError,hn]
    · simp [baurAnnularCutoffError,hs z hz]

theorem baur_annular_magD_zero_ae (B:ℝ) {l u:ℝ} {f:ℂ→ℂ}
    (hs:∀ z,z∉actualAnnulus l u→f z=0) (v:ℂ):
    ∀ᵐ z:ℂ ∂volume,z∉actualAnnulus l u→baurMagD B f v z=0 := by
  filter_upwards [actual_plane_norm_seam_null l,actual_plane_norm_seam_null u] with z hL hR hz
  have he:f=ᶠ[𝓝 z] (0:ℂ→ℂ) := by
    have hN:Tendsto (fun w:ℂ=>‖w‖) (𝓝 z) (𝓝 ‖z‖):=continuous_norm.continuousAt
    by_cases h:‖z‖<l
    · filter_upwards [hN (Iio_mem_nhds h)] with w hw
      exact hs w (fun H=>not_lt_of_ge (show ‖w‖≤l from le_of_lt hw) H.1)
    · have h':u<‖z‖:=by
        by_contra! hh
        exact hz ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm hL),lt_of_le_of_ne hh hR⟩
      filter_upwards [hN (Ioi_mem_nhds h')] with w hw
      exact hs w (fun H=>not_lt_of_ge (show u≤‖w‖ from le_of_lt hw) H.2)
  have hD:fderiv ℝ f z=0:=by simpa using he.fderiv_eq
  simp [baurMagD,actualMagneticDirectional,hD,hs z hz]

#print axioms baur_annular_error_L2
#print axioms baur_annular_magD_zero_ae
end BaurAnnulus
