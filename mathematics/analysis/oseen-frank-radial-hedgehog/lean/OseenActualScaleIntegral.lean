import OseenActualGlobalCartesian
open Set Real MeasureTheory Filter
noncomputable section
namespace OseenRecovery

theorem memBallRadius (y:Vec3) : y∈euclideanUnitBall ↔ radius y<1 := by
  change vdot y y<1 ↔ _
  rw [←radiusSq]
  have h0:0≤radius y:=Real.sqrt_nonneg _
  constructor <;> intro h <;> nlinarith only [h,h0]

theorem scaleMapVolume (s:ℝ) (hs:0<s) :
    Measure.map (fun y:Vec3=>s • y) volume=ENNReal.ofReal (s^3)⁻¹ • volume := by
  rw [Measure.map_addHaar_smul _ hs.ne',show Module.finrank ℝ Vec3=3 by rw [Module.finrank_pi];simp]
  congr 1
  rw [abs_of_pos (inv_pos.mpr (pow_pos hs _))]

theorem scaleAE (s:ℝ) (hs:0<s) {p:Vec3→Prop} (h:∀ᵐ y ∂volume,p y) :
    ∀ᵐ y ∂volume,p (s • y) := by
  have hm : AEMeasurable (fun y:Vec3=>s • y) volume:=(by fun_prop : Measurable (fun y:Vec3=>s • y)).aemeasurable
  apply (Measure.tendsto_ae_map hm).eventually
  rw [scaleMapVolume s hs]
  exact Measure.ae_smul_measure h _

theorem supportedWholeIntegrable (f:Vec3→ℝ) (hi:IntegrableOn f euclideanUnitBall volume)
    (h0:∀ᵐ y∂volume,y∉euclideanUnitBall→f y=0) : Integrable f volume := by
  have h:Integrable (euclideanUnitBall.indicator f) volume:=(integrable_indicator_iff ballMeasurable).2 hi
  apply h.congr
  filter_upwards [h0] with y hy
  by_cases h:y∈euclideanUnitBall <;> simp [h,hy]

theorem supportedWholeIntegral (f:Vec3→ℝ) (h0:∀ᵐ y∂volume,y∉euclideanUnitBall→f y=0) :
    (∫ y,f y)=(∫ y in euclideanUnitBall,f y) := by
  rw [←integral_indicator ballMeasurable]
  apply integral_congr_ae
  filter_upwards [h0] with y hy
  by_cases h:y∈euclideanUnitBall <;> simp [h,hy]

theorem scaleWholeIntegral (s:ℝ) (hs:0<s) {f:Vec3→ℝ} (hf:Integrable f volume) :
    (∫ y,f (s • y))=(s^3)⁻¹*(∫ y,f y) := by
  have hm : AEMeasurable (fun y:Vec3=>s • y) volume:=(by fun_prop : Measurable (fun y:Vec3=>s • y)).aemeasurable
  have hmeas:AEStronglyMeasurable f (Measure.map (fun y:Vec3=>s • y) volume):=by
    rw [scaleMapVolume s hs]
    exact hf.aestronglyMeasurable.smul_measure _
  rw [←integral_map hm hmeas,scaleMapVolume s hs,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le _)),smul_eq_mul]

theorem scaleSupportedIntegral (s:ℝ) (hs:1≤s) {f:Vec3→ℝ}
    (hi:IntegrableOn f euclideanUnitBall volume) (h0:∀ᵐ y∂volume,y∉euclideanUnitBall→f y=0) :
    (∫ y in euclideanUnitBall,f (s • y))=(s^3)⁻¹*(∫ y in euclideanUnitBall,f y) := by
  have hs0:0<s:=by linarith
  have hscaled:∀ᵐ y∂volume,y∉euclideanUnitBall→f (s • y)=0:=by
    filter_upwards [scaleAE s hs0 h0] with y hy
    intro hby
    apply hy
    rw [memBallRadius] at hby ⊢
    rw [radiusScale s y hs0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0≤radius y from Real.sqrt_nonneg _),le_of_not_gt hby]
  rw [←supportedWholeIntegral _ hscaled,scaleWholeIntegral s hs0 (supportedWholeIntegrable f hi h0),supportedWholeIntegral _ h0]

theorem scaleIntegrable (s:ℝ) (hs:0<s) {f:Vec3→ℝ} (hf:Integrable f volume) : Integrable (fun y=>f (s • y)) volume := by
  have hm : AEMeasurable (fun y:Vec3=>s • y) volume:=(by fun_prop : Measurable (fun y:Vec3=>s • y)).aemeasurable
  have hfi:Integrable f (Measure.map (fun y:Vec3=>s • y) volume):=by
    rw [scaleMapVolume s hs]
    exact hf.smul_measure (by simp)
  exact (integrable_map_measure hfi.aestronglyMeasurable hm).1 hfi

#print axioms scaleMapVolume
#print axioms scaleSupportedIntegral
#print axioms scaleIntegrable
end OseenRecovery
