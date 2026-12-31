import BaurIntegratedParseval
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 2000000

def baurSectorMass (f:ℂ→ℂ) (l u:ℝ) (m:ℤ) := ∫ r in l..u,r*‖baurModeCoeff f m r‖^2
def baurSectorEnergy (B:ℝ) (f:ℂ→ℂ) (l u:ℝ) (m:ℤ) := ∫ r in l..u,r*baurModeEnergy B f m r

theorem baur_polar_rect_integrable (g:ℂ→ℝ) (hg:Continuous g) (l u:ℝ):
    Integrable (fun r=>r*(∫ θ,g (actualPolarPoint r θ) ∂baurCircleMeasure)) (volume.restrict (Ioc l u)) := by
  have hCont : Continuous (fun p:ℝ×ℝ=>p.1*g (actualPolarPoint p.1 p.2)) :=
    continuous_fst.mul (hg.comp baur_polar_point_smooth.continuous)
  have hInt : Integrable (fun p:ℝ×ℝ=>p.1*g (actualPolarPoint p.1 p.2))
      ((volume.restrict (Ioc l u)).prod baurCircleMeasure) := by
    unfold baurCircleMeasure
    rw [Measure.prod_restrict]
    exact (hCont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  letI : SFinite baurCircleMeasure := by unfold baurCircleMeasure;infer_instance
  have H:=hInt.integral_prod_left
  convert H using 1
  funext r
  dsimp only
  rw [MeasureTheory.integral_const_mul]

theorem baur_disk_mass_decomposition {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (l u:ℝ) (hl:0≤l) (hlu:l≤u):
    Summable (baurSectorMass f l u) ∧
    (∫ z in actualAnnulus l u,‖f z‖^2)=2*Real.pi*(∑' m:ℤ,baurSectorMass f l u m) := by
  let μ:Measure ℝ:=volume.restrict (Ioc l u)
  let F (m:ℤ) (r:ℝ) := r*‖baurModeCoeff f m r‖^2
  let G (r:ℝ) := (1/(2*Real.pi))*(r*(∫ θ,‖f (actualPolarPoint r θ)‖^2 ∂baurCircleMeasure))
  have hF (m:ℤ):AEStronglyMeasurable (F m) μ :=
    (continuous_id.mul ((baur_mode_contDiff_two hf m).continuous.norm.pow 2)).aestronglyMeasurable
  have hG:Integrable G μ := (baur_polar_rect_integrable (fun z=>‖f z‖^2) (hf.continuous.norm.pow 2) l u).const_mul _
  have hP:∀ᵐ r ∂μ,(∀ m,0≤F m r) ∧ Summable (fun m=>F m r) ∧ (∑' m,F m r)=G r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc l u))] with r hr
    have hr0:0≤r:=hl.trans hr.1.le
    have H:=baur_polar_circle_mass f hf.continuous r
    refine ⟨fun m=>mul_nonneg hr0 (sq_nonneg _),H.1.mul_left r,?_⟩
    dsimp [F,G]
    rw [tsum_mul_left,H.2]
    unfold baurPolar
    ring
  have H:=baur_integral_nonnegative_series (μ:=μ) F G hF hG hP
  have E : (fun m:ℤ=>∫ r,F m r ∂μ)=baurSectorMass f l u := by
    funext m
    unfold baurSectorMass
    rw [intervalIntegral.integral_of_le hlu]
  rw [E] at H
  refine ⟨H.1,?_⟩
  rw [baur_polar_integral_rect l u hl hlu (fun z=>‖f z‖^2) (hf.continuous.norm.pow 2),H.2]
  unfold G
  rw [MeasureTheory.integral_const_mul,intervalIntegral.integral_of_le hlu]
  have hπ : 2*Real.pi≠0 := by positivity
  change _=2*Real.pi*(1/(2*Real.pi)*(∫ r,r*(∫ θ,‖f (actualPolarPoint r θ)‖^2 ∂baurCircleMeasure) ∂μ))
  field_simp [hπ]
  rfl

theorem baur_disk_energy_decomposition {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (B l u:ℝ) (hl:0≤l) (hlu:l≤u):
    Summable (baurSectorEnergy B f l u) ∧
    (∫ z in actualAnnulus l u,actualMagneticEnergyDensity B f z)=
      2*Real.pi*(∑' m:ℤ,baurSectorEnergy B f l u m) := by
  let μ:Measure ℝ:=volume.restrict (Ioc l u)
  let F (m:ℤ) (r:ℝ) := r*baurModeEnergy B f m r
  let g (z:ℂ):ℝ:=actualMagneticEnergyDensity B f z
  have hg:Continuous g := (baur_mag_D_cont hf B 1).norm.pow 2 |>.add ((baur_mag_D_cont hf B Complex.I).norm.pow 2)
  let G (r:ℝ) := (1/(2*Real.pi))*(r*(∫ θ,g (actualPolarPoint r θ) ∂baurCircleMeasure))
  have hF (m:ℤ):AEStronglyMeasurable (F m) μ := by
    have hSlope:Measurable (baurSignedSlope B m) := by unfold baurSignedSlope;fun_prop
    have hD:Continuous (baurModeCoeffD f m) := by
      rw [←show deriv (baurModeCoeff f m)=baurModeCoeffD f m from funext fun r=>(baur_mode_hasDerivAt hf m r).deriv]
      exact (baur_mode_contDiff_two hf m).continuous_deriv (by norm_num)
    unfold F baurModeEnergy
    exact (measurable_id.mul ((hD.norm.pow 2).measurable.add
      ((hSlope.pow_const 2).mul ((baur_mode_contDiff_two hf m).continuous.norm.pow 2).measurable))).aestronglyMeasurable
  have hG:Integrable G μ := (baur_polar_rect_integrable g hg l u).const_mul _
  have hP:∀ᵐ r ∂μ,(∀ m,0≤F m r) ∧ Summable (fun m=>F m r) ∧ (∑' m,F m r)=G r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc l u))] with r hr
    have hr0:0<r:=hl.trans_lt hr.1
    have H:=baur_polar_circle_energy hf B r hr0
    refine ⟨fun m=>mul_nonneg hr0.le (by unfold baurModeEnergy;positivity),H.1.mul_left r,?_⟩
    dsimp [F,G,g]
    rw [tsum_mul_left,H.2]
    ring
  have H:=baur_integral_nonnegative_series (μ:=μ) F G hF hG hP
  have E : (fun m:ℤ=>∫ r,F m r ∂μ)=baurSectorEnergy B f l u := by
    funext m
    unfold baurSectorEnergy
    rw [intervalIntegral.integral_of_le hlu]
  rw [E] at H
  refine ⟨H.1,?_⟩
  rw [baur_polar_integral_rect l u hl hlu g hg,H.2]
  unfold G
  rw [MeasureTheory.integral_const_mul,intervalIntegral.integral_of_le hlu]
  have hπ : 2*Real.pi≠0 := by positivity
  change _=2*Real.pi*(1/(2*Real.pi)*(∫ r,r*(∫ θ,g (actualPolarPoint r θ) ∂baurCircleMeasure) ∂μ))
  field_simp [hπ]
  rfl

#print axioms baur_disk_mass_decomposition
#print axioms baur_disk_energy_decomposition
end BaurAnnulus
