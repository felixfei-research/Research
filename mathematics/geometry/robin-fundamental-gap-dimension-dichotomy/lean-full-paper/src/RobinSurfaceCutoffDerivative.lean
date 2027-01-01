import RobinGaugeLevelNull

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem centered_gauge_continuous (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    Continuous (centeredGauge K c) :=
  (radial_gauge_continuous K hc).comp (continuous_id.sub continuous_const)

theorem centered_gauge_hasFDerivAt (K : Region dim) (c x : Point dim)
    (h : DifferentiableAt ℝ (radialGauge K c) (x-c)) :
    HasFDerivAt (centeredGauge K c) (fderiv ℝ (radialGauge K c) (x-c)) x := by
  have H := h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const c)
  simpa [centeredGauge,ContinuousLinearMap.comp_id] using H

theorem shell_cutoff_derivative_inner (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) {x : Point dim}
    (hlo : 1-ε<centeredGauge K c x) (hhi : centeredGauge K c x<1)
    (h : DifferentiableAt ℝ (radialGauge K c) (x-c)) :
    HasFDerivAt (shellCutoff K c ε) (-(ε⁻¹ • fderiv ℝ (radialGauge K c) (x-c))) x := by
  have H := ((centered_gauge_hasFDerivAt K c x h).const_sub 1).const_smul ε⁻¹
  have he : shellCutoff K c ε =ᶠ[𝓝 x] (fun y => ε⁻¹ • (1-centeredGauge K c y)) := by
    have hl := (centered_gauge_continuous K hc).continuousAt.eventually (Ioi_mem_nhds hlo)
    have hh := (centered_gauge_continuous K hc).continuousAt.eventually (Iio_mem_nhds hhi)
    filter_upwards [hl,hh] with y hylo hyhi
    have h0 : 0≤(1-centeredGauge K c y)/ε := div_nonneg (sub_nonneg.mpr hyhi.le) hε.le
    have h1 : (1-centeredGauge K c y)/ε≤1 := (div_le_iff₀ hε).2 (by linarith)
    rw [shellCutoff,max_eq_right h0,min_eq_right h1,smul_eq_mul,div_eq_mul_inv,mul_comm]
  apply HasFDerivAt.congr_of_eventuallyEq _ he
  simpa [Pi.smul_apply,smul_neg] using H

theorem shell_cutoff_derivative_outer (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) {x : Point dim} (hlo : centeredGauge K c x<1-ε) :
    HasFDerivAt (𝕜:=ℝ) (shellCutoff K c ε) 0 x := by
  have hE : shellCutoff K c ε =ᶠ[𝓝 x] (fun _=>1) := by
    filter_upwards [(centered_gauge_continuous K hc).continuousAt.eventually (Iio_mem_nhds hlo)] with y hy
    exact shell_cutoff_one K c hε hy.le
  exact (hasFDerivAt_const (𝕜:=ℝ) (c:=(1:ℝ)) x).congr_of_eventuallyEq hE

theorem shell_cutoff_derivative_exterior (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) {x : Point dim} (hhi : 1<centeredGauge K c x) :
    HasFDerivAt (𝕜:=ℝ) (shellCutoff K c ε) 0 x := by
  have hE : shellCutoff K c ε =ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [(centered_gauge_continuous K hc).continuousAt.eventually (Ioi_mem_nhds hhi)] with y hy
    exact shell_cutoff_outside K hc hε (fun h => (not_lt_of_ge hy.le) ((centered_gauge_interior K hc y).2 h))
  exact (hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) x).congr_of_eventuallyEq hE

theorem shell_cutoff_derivative_ae (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) (v : Point dim) :
    (fun x=>lineDeriv ℝ (shellCutoff K c ε) x v) =ᵐ[volume]
      fun x=> {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}.indicator
        (fun x => -(ε⁻¹ * fderiv ℝ (radialGauge K c) (x-c) v)) x := by
  obtain ⟨C,hC⟩ := radial_gauge_lipschitz K hc
  have hA : ∀ᵐ x : Point dim ∂volume, DifferentiableAt ℝ (radialGauge K c) x := hC.ae_differentiableAt
  have hm := measurePreserving_add_right (volume : Measure (Point dim)) (-c)
  have hG : ∀ᵐ x : Point dim ∂volume, DifferentiableAt ℝ (radialGauge K c) (x-c) := by
    simpa only [sub_eq_add_neg] using hm.quasiMeasurePreserving.ae hA
  have hn0 : ∀ᵐ x : Point dim ∂volume, centeredGauge K c x ≠ 1-ε := by
    exact ae_iff.mpr (by simpa only [not_ne_iff] using centered_gauge_level_null K hc (sub_pos.mpr hε1))
  have hn1 : ∀ᵐ x : Point dim ∂volume, centeredGauge K c x ≠ 1 := by
    exact ae_iff.mpr (by simpa only [not_ne_iff] using centered_gauge_level_null K hc (by norm_num : (0:ℝ)<1))
  filter_upwards [hG,hn0,hn1] with x hx h0 h1
  by_cases hlo : 1-ε<centeredGauge K c x
  · by_cases hhi : centeredGauge K c x<1
    · have H := shell_cutoff_derivative_inner K hc hε hlo hhi hx
      rw [H.differentiableAt.lineDeriv_eq_fderiv,H.fderiv,indicator_of_mem (show x ∈ {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1} from ⟨hlo,hhi⟩)]
      simp
    · have H := shell_cutoff_derivative_exterior K hc hε (lt_of_le_of_ne (le_of_not_gt hhi) (Ne.symm h1))
      rw [H.differentiableAt.lineDeriv_eq_fderiv,H.fderiv,indicator_of_notMem (fun h=>hhi h.2)]
      rfl
  · have H := shell_cutoff_derivative_outer K hc hε (lt_of_le_of_ne (le_of_not_gt hlo) h0)
    rw [H.differentiableAt.lineDeriv_eq_fderiv,H.fderiv,indicator_of_notMem (fun h=>hlo h.1)]
    rfl

#print axioms shell_cutoff_derivative_ae
end RobinFull
