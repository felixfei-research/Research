import RobinTrialLineReadout
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
theorem core_trial_axial_point_bound (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} {x y:ℝ} (hx:x∈Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ))
    (hy:y∈Icc (K.floor x) (K.roof x)) (hg:DifferentiableAt ℝ g x)
    (hk:DifferentiableAt ℝ (physicalCoreFrequency K β) x) (hc:DifferentiableAt ℝ (physicalCoreMidline K) x) :
    (lineDeriv ℝ (physicalCoreTrial K β hβ g) (planeCart x y) (EuclideanSpace.single (0:Fin 2) 1))^2≤
      2*(deriv g x)^2+2*(144*π/alignedLocalizationRadius K β)^2*(g x)^2 := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let k:=physicalCoreFrequency K β
  let c:=physicalCoreMidline K
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hx':x∈Ioo (0:ℝ) 1:=by
    have H:=core_physical_interval_trim K hβ (Ioo_subset_Icc_self hx)
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have hX:=Ioo_subset_Icc_self hx
  have hN:Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)∈𝓝 x:=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  have hKD : |deriv k x| ≤128*π/(r*e) := by
    have H:=hk.hasDerivAt.le_of_lipschitzOn hN (core_physical_frequency_lip K hβ hLarge)
    change ‖deriv k x‖≤((128*π/(r*e)).toNNReal:ℝ) at H
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (show 0≤128*π/(r*e) by positivity)] using H
  have hCD : |deriv c x| ≤8*e/r := by
    have H:=hc.hasDerivAt.le_of_lipschitzOn hN (core_physical_midline_lip K hβ)
    change ‖deriv c x‖≤((8*e/r).toNNReal:ℝ) at H
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (show 0≤8*e/r by positivity)] using H
  have hK:|k x| ≤2*π/e := by
    have H:=moving_frequency_abs (mul_pos hβ he) (core_physical_width_bound K hβ hLarge hX).1
    unfold k physicalCoreFrequency
    rw [abs_div,abs_of_pos he,abs_of_nonneg H.1]
    exact div_le_div_of_nonneg_right H.2 he.le
  have hY:|y-c x| ≤e:=by
    have hW:K.width x≤e:=(aligned_thickness_spec K).2.2 _ (Ioo_subset_Icc_self hx')
    change K.roof x-K.floor x≤e at hW
    unfold c physicalCoreMidline
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hY1: y∈Icc (-1:ℝ) 1:=by
    have hp:planeCart x y∈K.carrier:=by change y∈K.verticalSection x;rw [K.verticalSection_eq_Icc (Ioo_subset_Icc_self hx')];exact hy
    have H:=aligned_vertical_abs_le_thickness K hp
    rw [planeCart_y] at H
    exact abs_le.mp (H.trans (aligned_thickness_le_one K))
  have hPhase:|deriv k x*(y-c x)-k x*deriv c x| ≤144*π/r := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have H1:=mul_le_mul hKD hY (abs_nonneg _) (by positivity : 0≤128*π/(r*e))
    have H2:=mul_le_mul hK hCD (abs_nonneg _) (by positivity : 0≤2*π/e)
    calc
      _≤(128*π/(r*e))*e+(2*π/e)*(8*e/r):=add_le_add H1 H2
      _=_:=by field_simp [he.ne',hr.ne'];ring
  rw [core_trial_axial_derivative K hβ hx hY1 hg hk hc]
  change (deriv g x*cos (k x*(y-c x))-g x*sin (k x*(y-c x))*(deriv k x*(y-c x)-k x*deriv c x))^2≤_
  let A:=deriv g x*cos (k x*(y-c x))
  let B:=g x*sin (k x*(y-c x))*(deriv k x*(y-c x)-k x*deriv c x)
  have hA : |A| ≤ |deriv g x|:=by unfold A;rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hB : |B| ≤ |g x| * (144*π/r) := by
    unfold B
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) hPhase (abs_nonneg _) (abs_nonneg _)
  have hA' := pow_le_pow_left₀ (abs_nonneg A) hA 2
  have hB' := pow_le_pow_left₀ (abs_nonneg B) hB 2
  rw [sq_abs,sq_abs] at hA'
  rw [sq_abs] at hB'
  rw [show (|g x| * (144*π/r))^2=(g x)^2*(144*π/r)^2 by rw [mul_pow,sq_abs]] at hB'
  change (A-B)^2≤2*(deriv g x)^2+2*(144*π/r)^2*(g x)^2
  nlinarith [sq_nonneg (A+B)]
#print axioms core_trial_axial_point_bound
end RobinFull
