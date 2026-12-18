import EndoInnerProfile
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
open EndoSpray

def tubeDominating (D t : ℝ) := (9/5:ℝ)*stepDom D 1 t

theorem tubeProfile_dom {D t v : ℝ} (ht : 0<t) (hv : 0≤v) (hb : v≤t^(-2/D)) :
    ‖tubeProfile v‖≤tubeDominating D t := by
  rw [Real.norm_eq_abs,abs_of_nonneg (tubeProfile_nonneg _)]
  unfold tubeDominating stepDom
  simp only [Real.sqrt_one,mul_one]
  split_ifs
  · have H := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_eq_rpow (t^(-2/D)),← Real.rpow_mul ht.le,show (-2/D)*(1/2:ℝ) = -1/D by ring] at H
    exact (tubeProfile_sqrt_bound hv).trans (by linarith)
  · exact (tubeProfile_linear_bound hv).trans (by linarith)

def tubeLimitConstant (D : ℝ) : ℝ :=
  ∫ t in Ioi 0, tubeProfile (t^(-2/D))

theorem tubeLimitConstant_pos {D : ℝ} (hD : 1<D) (hD₂ : D<2) : 0<tubeLimitConstant D := by
  let f := fun t : ℝ => tubeProfile (t^(-2/D))
  have hM : Measurable f := tubeProfile_measurable.comp (measurable_id.pow_const _)
  have hI : Integrable f (volume.restrict (Ioi (0:ℝ))) := by
    apply ((stepDom_integrable (K:=1) hD hD₂).const_mul (9/5)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := tubeProfile_dom ht (Real.rpow_nonneg ht.le _) (le_rfl : t^(-2/D)≤_)
    simp only [tubeDominating,Pi.mul_apply] at h ⊢
    exact h
  unfold tubeLimitConstant
  apply (integral_pos_iff_support_of_nonneg (fun x => tubeProfile_nonneg _) hI).mpr
  have hS : Ioc (0:ℝ) 1 ⊆ Function.support f := by
    intro t ht
    have hv := Real.rpow_pos_of_pos ht.1 (-2/D)
    change f t≠0
    unfold f tubeProfile
    rw [if_pos hv]
    exact (mul_pos hv (pairTube_positive (by positivity))).ne'
  have H := measure_mono (μ:=volume.restrict (Ioi (0:ℝ))) hS
  have hV : (volume.restrict (Ioi (0:ℝ))) (Ioc (0:ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr (fun x hx => hx.1),Real.volume_Ioc]
    norm_num
  rw [hV] at H
  exact zero_lt_one.trans_le H

theorem printed_inner_profile_limit {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ) :
    Tendsto (fun J : ℝ => ∫ t in Ioi 0, tubeProfile (paperEnergyAt D (2*q) J t)) atTop
      (𝓝 (tubeLimitConstant D)) := by
  apply tendsto_integral_filter_of_dominated_convergence (tubeDominating D)
  · exact Eventually.of_forall fun J => (tubeProfile_measurable.comp
      (paperEnergy_meas D (2*q) J)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have H := paperEnergy_le (p:=2*q) (show 0<D by linarith) hJ ht
    exact tubeProfile_dom ht H.1 H.2
  · exact (stepDom_integrable (K:=1) hD hD₂).const_mul (9/5)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (tubeProfile_continuousAt (Real.rpow_pos_of_pos ht (-2/D))).tendsto.comp
      (paperEnergy_limit (2*q) ht)

def weightedTubeCount (D : ℝ) (q : ℕ) (J : ℝ) : ℝ :=
  (∑' j, tubeProfile (J^(2/D)*paperScale D (2*q) j^2))/J

theorem weightedTubeCount_is_profileIntegral {D : ℝ} (hD : 1<D) (hD₂ : D<2)
    (q : ℕ) {J : ℝ} (hJ : 0<J) :
    (∫ t in Ioi 0, tubeProfile (paperEnergyAt D (2*q) J t)) = weightedTubeCount D q J := by
  let f := fun t : ℝ => tubeProfile (paperEnergyAt D (2*q) J t)
  let g := fun j : ℕ => tubeProfile (J^(2/D)*paperScale D (2*q) j^2)
  have hf : Integrable f (volume.restrict (Ioi (0:ℝ))) := by
    apply ((stepDom_integrable (K:=1) hD hD₂).const_mul (9/5)).mono'
      ((tubeProfile_measurable.comp (paperEnergy_meas D (2*q) J)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have H := paperEnergy_le (p:=2*q) (show 0<D by linarith) hJ ht
    exact tubeProfile_dom ht H.1 H.2
  have he : f=cellStep J g := by
    funext t
    exact congrArg tubeProfile (paperEnergy_is_scaled (2*q) hJ t)
  simp only [weightedTubeCount]
  change (∫ t, f t ∂(volume.restrict (Ioi (0:ℝ)))) = (∑' j,g j)/J
  rw [he] at hf ⊢
  exact integral_step hJ g hf

theorem weightedTubeCount_limit {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ) :
    Tendsto (weightedTubeCount D q) atTop (𝓝 (tubeLimitConstant D)) :=
  (printed_inner_profile_limit hD hD₂ q).congr' ((eventually_gt_atTop (0:ℝ)).mono
    fun J hJ => weightedTubeCount_is_profileIntegral hD hD₂ q hJ)

#print axioms tubeLimitConstant_pos
#print axioms weightedTubeCount_limit
end EndoJordan
