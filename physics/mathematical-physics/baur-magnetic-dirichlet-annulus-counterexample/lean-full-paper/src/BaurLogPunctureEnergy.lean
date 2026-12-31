import BaurLogPunctureCutoff
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1600000

theorem baur_log_deriv_compact {t:ℝ} (ht:0<t) (v:ℂ):
    HasCompactSupport (fun z:ℂ=>fderiv ℝ (baurLogCutoff t) z v) := by
  have hs:Function.support (fun z:ℂ=>fderiv ℝ (baurLogCutoff t) z v)⊆Metric.closedBall 0 (Real.exp (-t)) := by
    intro z hz
    by_contra H
    have he:Real.exp (-t)<‖z‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using H
    exact hz (by dsimp only;rw [baur_log_cutoff_deriv_zero ht (Or.inr he)];rfl)
  exact (isCompact_closedBall (0:ℂ) _).of_isClosed_subset isClosed_closure
    (closure_minimal hs Metric.isClosed_closedBall)

theorem baur_log_cutoff_deriv_integral {t M:ℝ} (ht:0<t) (hM:0≤M)
    (hMb:∀ x:ℝ,|deriv Real.smoothTransition x|≤M) (v:ℂ):
    (∫ z:ℂ,(fderiv ℝ (baurLogCutoff t) z v)^2)≤2*Real.pi*(M*‖v‖)^2/t := by
  let l:=Real.exp (-2*t)
  let u:=Real.exp (-t)
  have hl:0<l:=Real.exp_pos _
  have hu:0<u:=Real.exp_pos _
  have hlu:l<u:=Real.exp_lt_exp.mpr (by linarith)
  let G (z:ℂ):ℝ:=(M*‖v‖/(max l ‖z‖*t))^2
  have hG:Continuous G := by
    unfold G
    exact (continuous_const.div ((continuous_const.max continuous_norm).mul continuous_const)
      (fun z=>(mul_pos (hl.trans_le (le_max_left _ _)) ht).ne')).pow 2
  have hGi:IntegrableOn G (actualAnnulus l u) := by
    apply (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) u)).mono_set
    intro z hz
    simpa [Metric.mem_closedBall,dist_zero_right] using hz.2.le
  have hD:Continuous (fun z:ℂ=>fderiv ℝ (baurLogCutoff t) z v) :=
    ((baur_log_cutoff_smooth ht).continuous_fderiv
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))).clm_apply continuous_const
  have hDi:Integrable (fun z:ℂ=>(fderiv ℝ (baurLogCutoff t) z v)^2) := by
    simp only [pow_two]
    exact (hD.mul hD).integrable_of_hasCompactSupport (baur_log_deriv_compact ht v).mul_left
  have H:(∫ z:ℂ,(fderiv ℝ (baurLogCutoff t) z v)^2)≤∫ z,(actualAnnulus l u).indicator G z := by
    apply integral_mono_ae hDi ((integrable_indicator_iff (actual_annulus_measurable l u)).2 hGi)
    filter_upwards [actual_plane_norm_seam_null l,actual_plane_norm_seam_null u] with z hzl hzu
    by_cases hz:z∈actualAnnulus l u
    · rw [Set.indicator_of_mem hz]
      have hnorm:0<‖z‖:=hl.trans hz.1
      have hh:=baur_log_cutoff_deriv_bound ht hM hMb (norm_pos_iff.mp hnorm) v
      have hh':|fderiv ℝ (baurLogCutoff t) z v|≤M*‖v‖/(‖z‖*t):=hh
      unfold G
      rw [max_eq_right hz.1.le]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0≤M*‖v‖/(‖z‖*t))];exact hh')
    · rw [Set.indicator_of_notMem hz]
      have hn:¬(l<‖z‖∧‖z‖<u):=hz
      have h:‖z‖<l∨u<‖z‖ := by
        rcases not_and_or.mp hn with H|H
        · exact Or.inl (lt_of_le_of_ne (le_of_not_gt H) hzl)
        · exact Or.inr (lt_of_le_of_ne (le_of_not_gt H) hzu.symm)
      rw [baur_log_cutoff_deriv_zero ht h]
      simp
  rw [MeasureTheory.integral_indicator (actual_annulus_measurable l u)] at H
  refine H.trans_eq ?_
  let U (r:ℝ):ℝ:=M*‖v‖/(r*t)
  have hGid : (∫ z in actualAnnulus l u,G z)=
      ∫ z in actualAnnulus l u,‖actualPlaneMode 0 (fun r=>(U r:ℂ)) z‖^2 := by
    apply setIntegral_congr_fun (actual_annulus_measurable l u)
    intro z hz
    unfold G U actualPlaneMode actualAngularPhase
    rw [max_eq_right hz.1.le]
    simp [Complex.norm_real,sq_abs,abs_of_nonneg hM,abs_of_pos ht]
  rw [hGid,show (0:ℤ)=((0:ℕ):ℤ) by norm_num,actual_plane_norm_real l u hl.le 0 U]
  have hI : (∫ r in Ioo l u,(U r)^2*r)= (M*‖v‖)^2/t := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlu.le]
    calc
      _=(∫ r in l..u,((M*‖v‖)^2/t^2)*(1/r)) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hlu.le] at hr
        dsimp [U]
        field_simp [(hl.trans_le hr.1).ne',ht.ne']
      _=_ := by
        rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos hl hu]
        have H : Real.log (u/l)=t := by dsimp [u,l];rw [←Real.exp_sub,Real.log_exp];ring
        rw [H]
        field_simp
  rw [hI]
  ring

#print axioms baur_log_deriv_compact
#print axioms baur_log_cutoff_deriv_integral
end BaurAnnulus
