import BaurCircleCoeffCalculus
import BaurActualMagneticPlaneEnergy
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 1400000

def baurPolar (f:ℂ→ℂ) (r θ:ℝ):ℂ:=f (actualPolarPoint r θ)
def baurPolarDr (f:ℂ→ℂ) (r θ:ℝ):ℂ:=(fderiv ℝ f (actualPolarPoint r θ)) (actualRadialUnit θ)
def baurPolarDθ (f:ℂ→ℂ) (r θ:ℝ):ℂ:=(fderiv ℝ f (actualPolarPoint r θ)) ((r:ℂ)*Complex.I*actualRadialUnit θ)

theorem baur_radial_unit_smooth : ContDiff ℝ (↑(⊤:ℕ∞)) actualRadialUnit := by
  unfold actualRadialUnit actualAngularPhase
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem baur_polar_point_smooth : ContDiff ℝ (↑(⊤:ℕ∞)) (fun q:ℝ×ℝ=>actualPolarPoint q.1 q.2) := by
  unfold actualPolarPoint
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (baur_radial_unit_smooth.comp contDiff_snd)

theorem baur_polar_dr_hasDerivAt {f:ℂ→ℂ} (hf:Differentiable ℝ f) (r θ:ℝ):
    HasDerivAt (fun s=>baurPolar f s θ) (baurPolarDr f r θ) r := by
  have hc:HasDerivAt (fun t:ℝ=>actualPolarPoint t θ) (actualRadialUnit θ) r:=by
    have hd0:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
    simpa [actualPolarPoint] using hd0.mul_const (actualRadialUnit θ)
  exact (hf (actualPolarPoint r θ)).hasFDerivAt.comp_hasDerivAt r hc

theorem baur_polar_dtheta_hasDerivAt {f:ℂ→ℂ} (hf:Differentiable ℝ f) (r θ:ℝ):
    HasDerivAt (baurPolar f r) (baurPolarDθ f r θ) θ := by
  have hu:HasDerivAt actualRadialUnit (Complex.I*actualRadialUnit θ) θ := by
    simpa [actualRadialUnit] using actual_angular_phase_derivative (-1) θ
  have hc:HasDerivAt (actualPolarPoint r) ((r:ℂ)*Complex.I*actualRadialUnit θ) θ := by
    simpa [actualPolarPoint,mul_assoc] using hu.const_mul (r:ℂ)
  exact (hf (actualPolarPoint r θ)).hasFDerivAt.comp_hasDerivAt θ hc

theorem baur_polar_periodic_endpoint (f:ℂ→ℂ) (r:ℝ):
    baurPolar f r Real.pi=baurPolar f r (-Real.pi) := by
  simp [baurPolar,actual_polar_point_eq,Complex.polarCoord_symm_apply]

theorem baur_polar_dr_contDiff {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f):
    ContDiff ℝ 1 (fun q:ℝ×ℝ=>baurPolarDr f q.1 q.2) := by
  unfold baurPolarDr
  have h := hf.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)
  exact (h.comp (baur_polar_point_smooth.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top)))).clm_apply
    ((baur_radial_unit_smooth.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))).comp contDiff_snd)

theorem baur_polar_cont {f:ℂ→ℂ} (hf:Continuous f):
    Continuous (fun q:ℝ×ℝ=>baurPolar f q.1 q.2) := hf.comp baur_polar_point_smooth.continuous

theorem baur_polar_dtheta_cont {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f):
    Continuous (fun q:ℝ×ℝ=>baurPolarDθ f q.1 q.2) := by
  unfold baurPolarDθ
  exact ((hf.continuous_fderiv (by norm_num)).comp baur_polar_point_smooth.continuous).clm_apply
    (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul
      (baur_radial_unit_smooth.continuous.comp continuous_snd))

def baurModeCoeff (f:ℂ→ℂ) (m:ℤ) (r:ℝ) := baurCircleCoeff (baurPolar f r) m
def baurModeCoeffD (f:ℂ→ℂ) (m:ℤ) (r:ℝ) := baurCircleCoeff (baurPolarDr f r) m

theorem baur_mode_hasDerivAt {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (m:ℤ) (r:ℝ):
    HasDerivAt (baurModeCoeff f m) (baurModeCoeffD f m r) r :=
  baur_circle_coeff_parameter_derivative (baurPolar f) (baurPolarDr f) m
    (baur_polar_cont hf.continuous) (baur_polar_dr_contDiff hf).continuous
    (baur_polar_dr_hasDerivAt (hf.differentiable (by norm_num))) r

theorem baur_mode_theta_coeff {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (m:ℤ) (r:ℝ):
    baurCircleCoeff (baurPolarDθ f r) m= -(m:ℂ)*Complex.I*baurModeCoeff f m r := by
  exact baur_circle_coeff_derivative_angle (baurPolar f r) (baurPolarDθ f r) m
    (baur_polar_dtheta_hasDerivAt (hf.differentiable (by norm_num)) r)
    ((baur_polar_dtheta_cont hf).comp (continuous_const.prodMk continuous_id))
    (baur_polar_periodic_endpoint f r)

theorem baur_mode_contDiff_two {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (m:ℤ):
    ContDiff ℝ 2 (baurModeCoeff f m) := by
  let G := fun q:ℝ×ℝ=>baurPolarDr f q.1 q.2
  have hG : ContDiff ℝ 1 G := baur_polar_dr_contDiff hf
  let D := fun r θ:ℝ=>fderiv ℝ G (r,θ) (1,0)
  have hD : Continuous (fun q:ℝ×ℝ=>D q.1 q.2) := by
    exact (hG.continuous_fderiv le_rfl).clm_apply continuous_const
  have hder (r θ:ℝ):HasDerivAt (fun s=>baurPolarDr f s θ) (D r θ) r := by
    have hc : HasDerivAt (fun s:ℝ=>(s,θ)) (1,0) r := (hasDerivAt_id r).prod (hasDerivAt_const r θ)
    exact ((hG.differentiable le_rfl) (r,θ)).hasFDerivAt.comp_hasDerivAt r hc
  have H (r:ℝ):HasDerivAt (baurModeCoeffD f m) (baurCircleCoeff (D r) m) r :=
    baur_circle_coeff_parameter_derivative (baurPolarDr f) D m hG.continuous hD hder r
  have hDcont : Continuous (baurModeCoeffD f m) := continuous_iff_continuousAt.mpr fun r=>(H r).continuousAt
  have hDDcont : Continuous (fun r=>baurCircleCoeff (D r) m) := by
    -- Continuity of the differentiated coefficient follows directly from bounded-parameter integral convergence.
    apply continuous_iff_continuousAt.mpr
    intro r
    unfold baurCircleCoeff
    apply Filter.Tendsto.const_smul
    let p:=actualAngularPhase (-m)
    have hp : Continuous p := continuous_iff_continuousAt.mpr fun θ=>(actual_angular_phase_derivative (-m) θ).continuousAt
    let R:=Icc (r-1) (r+1) ×ˢ Icc (-Real.pi) Real.pi
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact R).bddAbove_image hD.norm.continuousOn
    let K:=max C 0
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ :ℝ=>K)
    · exact Eventually.of_forall fun s=>(hp.mul (hD.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds r (by norm_num:0<(1:ℝ))] with s hs
      unfold baurCircleMeasure
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [norm_mul,actual_angular_phase_norm,one_mul]
      rw [Metric.mem_ball,Real.dist_eq] at hs
      have hR : (s,θ)∈R := ⟨⟨by linarith [(abs_lt.mp hs).1],by linarith [(abs_lt.mp hs).2]⟩,Ioc_subset_Icc_self hθ⟩
      exact (hC (mem_image_of_mem _ hR)).trans (le_max_left _ _)
    · exact ((continuous_const : Continuous (fun _ :ℝ=>K)).intervalIntegrable (-Real.pi) Real.pi).1
    · apply ae_of_all _
      intro θ
      exact (continuous_const.mul (hD.comp (continuous_id.prodMk continuous_const))).continuousAt
  have hD1 : ContDiff ℝ 1 (baurModeCoeffD f m) := contDiff_one_iff_deriv.mpr
    ⟨fun r=>(H r).differentiableAt,by
      rw [show deriv (baurModeCoeffD f m)=(fun r=>baurCircleCoeff (D r) m) from funext fun r=>(H r).deriv]
      exact hDDcont⟩
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  refine ⟨fun r=>(baur_mode_hasDerivAt hf m r).differentiableAt,?_,?_⟩
  · exact by simp
  · rw [show deriv (baurModeCoeff f m)=baurModeCoeffD f m from funext fun r=>(baur_mode_hasDerivAt hf m r).deriv]
    exact hD1

#print axioms baur_polar_point_smooth
#print axioms baur_mode_hasDerivAt
#print axioms baur_mode_theta_coeff
#print axioms baur_mode_contDiff_two
end BaurAnnulus
