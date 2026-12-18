import WilsonEdgeMap

noncomputable section
namespace WilsonUpper
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {X : Type*} [MeasurableSpace X]

theorem lintegral_fin_independent_product {l : ℕ} (μ : Fin l → Measure X)
    [∀ i, SigmaFinite (μ i)] (f : Fin l → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin l → X, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction l with
  | zero => simp
  | succ l IH =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => X) 0).symm
    have hp : MeasurePreserving e ((μ 0).prod (Measure.pi (fun i : Fin l => μ i.succ))) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have he (p : X × (Fin l → X)) : e p = @Fin.cons l (fun _ => X) p.1 p.2 := by
      change @Fin.insertNth l (fun _ => X) 0 p.1 p.2 = _
      exact Fin.insertNth_zero _ _
    rw [← hp.lintegral_comp_emb e.measurableEmbedding]
    simp_rw [he,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have Hg : Measurable (fun x : Fin l → X => ∏ i, f i.succ (x i)) := by
      exact Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin l → X => ∏ i, f i.succ (x i))
      (hf 0).aemeasurable Hg.aemeasurable,IH (fun i => μ i.succ)
      (fun i => f i.succ) (fun i => hf i.succ)]


theorem pi_withDensity_finite {l : ℕ} (μ : Fin l → Measure X)
    [∀ i, SigmaFinite (μ i)] (w : Fin l → X → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    [∀ i, SigmaFinite ((μ i).withDensity (w i))] :
    Measure.pi (fun i => (μ i).withDensity (w i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, w i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    lintegral_fin_independent_product _ w hw]
  congr 1
  funext i
  rw [withDensity_apply _ (hs i)]

#print axioms pi_withDensity_finite
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {X : Type*} [MeasurableSpace X]

def normDensity (μ : Measure X) (w : X → ℝ≥0∞) : Measure X :=
  (∫⁻ x, w x ∂μ)⁻¹ • μ.withDensity w

theorem normDensity_eq_tiltedLaw (μ : Measure X) [IsProbabilityMeasure μ] (w : X → NNReal)
    (hW : BoundedMeasurable (fun x => (w x : ℝ))) :
    normDensity μ (fun x => (w x : ℝ≥0∞)) = tiltedLaw μ w := by
  unfold normDensity tiltedLaw tiltZ
  rw [ofReal_integral_eq_lintegral_ofReal (hW.integrable μ)
    (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg (w x))]
  simp only [ENNReal.ofReal_coe_nnreal]

theorem normDensity_pi {l : ℕ} (μ : Fin l → Measure X)
    [∀ i, SigmaFinite (μ i)] (w : Fin l → X → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    [∀ i, SigmaFinite (normDensity (μ i) (w i))]
    (hZ : ∀ i, (∫⁻ x, w i x ∂μ i) ≠ ∞) :
    Measure.pi (fun i => normDensity (μ i) (w i)) =
      normDensity (Measure.pi μ) (fun x => ∏ i, w i (x i)) := by
  let z := fun i => ∫⁻ x, w i x ∂μ i
  let d := fun i x => (z i)⁻¹*w i x
  have hnorm (i : Fin l) : normDensity (μ i) (w i) = (μ i).withDensity (d i) := by
    unfold normDensity d z
    rw [← withDensity_smul _ (hw i)]
    rfl
  haveI (i : Fin l) : SigmaFinite ((μ i).withDensity (d i)) := hnorm i ▸ inferInstance
  simp_rw [hnorm]
  rw [pi_withDensity_finite μ d (fun i => measurable_const.mul (hw i))]
  unfold normDensity
  rw [lintegral_fin_independent_product μ w hw]
  congr 1
  have hh : (fun x : Fin l → X => ∏ i, d i (x i)) =
      (∏ i, (z i)⁻¹) • (fun x : Fin l → X => ∏ i, w i (x i)) := by
    funext x
    unfold d
    exact Finset.prod_mul_distrib
  have Hw : Measurable (fun x : Fin l → X => ∏ i, w i (x i)) :=
    Finset.measurable_prod _ (fun i _ => (hw i).comp (measurable_pi_apply i))
  rw [hh, withDensity_smul _ Hw]
  rw [ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (hZ j)

#print axioms normDensity_pi
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {X : Type*} [MeasurableSpace X]

theorem normDensity_smul (μ : Measure X) (w : X → ℝ≥0∞) (c : ℝ≥0∞)
    (hc₀ : c ≠ 0) (hcTop : c ≠ ∞) :
    normDensity (c • μ) w = normDensity μ w := by
  unfold normDensity
  rw [lintegral_smul_measure,smul_eq_mul,withDensity_smul_measure,smul_smul,
    ENNReal.mul_inv, mul_right_comm, ENNReal.inv_mul_cancel hc₀ hcTop,
    one_mul]
  · left; exact hc₀
  · left; exact hcTop

theorem normDensity_twice (μ : Measure X) {v w : X → ℝ≥0∞}
    (hv : Measurable v) (hw : Measurable w)
    (h₀ : (∫⁻ x, v x ∂μ) ≠ 0) (hTop : (∫⁻ x, v x ∂μ) ≠ ∞) :
    normDensity (normDensity μ v) w = normDensity μ (v*w) := by
  unfold normDensity at ⊢
  change normDensity ((∫⁻ x, v x ∂μ)⁻¹ • μ.withDensity v) w = _
  rw [normDensity_smul _ _ _ (by simpa using hTop) (by simpa using h₀),
    normDensity, lintegral_withDensity_eq_lintegral_mul μ hv hw,← withDensity_mul μ hv hw]

def arcDensity (β : ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (vonMisesWeight β x)
def circleDensity (β : ℝ) (x : CircleAngle) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (β*circleCos x))

theorem angleLaw_eq_normDensity_arc (β : ℝ) :
    angleLaw β = normDensity angleVolume (arcDensity β) := by
  have hR : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hI : Integrable (vonMisesWeight β) angleVolume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      ((angleWeight_cont β).intervalIntegrable _ _)
  have hZ : ENNReal.ofReal (angleZ β) = ∫⁻ t, arcDensity β t ∂angleVolume := by
    rw [angleZ,intervalIntegral.integral_of_le hR]
    change ENNReal.ofReal (∫ t, vonMisesWeight β t ∂angleVolume) = _
    exact ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
  rw [angleLaw,normDensity,hZ]
  rfl

theorem angleLaw_0_scalar :
    angleLaw 0 = (ENNReal.ofReal (2*Real.pi))⁻¹ • angleVolume := by
  rw [angleLaw]
  have hZ : angleZ 0 = 2*Real.pi := by
    unfold angleZ vonMisesWeight
    simp only [zero_mul,Real.exp_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    ring
  rw [hZ]
  have H : (fun x => (angleWeightNN 0 x : ℝ≥0∞)) = 1 := by
    funext x; simp [angleWeightNN,vonMisesWeight]
  rw [H,withDensity_one]

theorem angleLaw_eq_weighted_uniform (β : ℝ) :
    angleLaw β = normDensity (angleLaw 0) (arcDensity β) := by
  rw [angleLaw_0_scalar,normDensity_smul _ _ _ (by exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (by simp [Real.pi_pos])]
  exact angleLaw_eq_normDensity_arc β

theorem normDensity_measure_preserving {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y} (h : MeasurePreserving F μ ν)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving F (normDensity μ (w ∘ F)) (normDensity ν w) := by
  have hZ : (∫⁻ x, (w∘F) x ∂μ) = ∫⁻ y, w y ∂ν := by
    simp only [Function.comp_apply]
    rw [← lintegral_map hw h.measurable,h.map_eq]
  refine ⟨h.measurable,?_⟩
  unfold normDensity
  rw [hZ,Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),withDensity_apply _ hs]
  have hId : (s.indicator w) ∘ F = (F ⁻¹' s).indicator (w ∘ F) := by
    funext x
    by_cases hh : F x ∈ s <;> simp [Function.comp_def,hh]
  rw [← lintegral_indicator (h.measurable hs),← lintegral_indicator hs,← hId]
  simp only [Function.comp_apply]
  rw [← lintegral_map (hw.indicator hs) h.measurable, h.map_eq]

#print axioms normDensity_measure_preserving
end WilsonUpper
end
