import RobinIntrinsicSurfaceUnique
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology ContDiff
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000
theorem bounded_normal_density_norm (μ ν : Measure (Point dim)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ≪ν) {N : Point dim→(Point dim→L[ℝ]ℝ)} (hN : ∀ᵐ x ∂μ,‖N x‖≤1) :
    ∀ᵐ x ∂ν,‖(μ.rnDeriv ν x).toReal • N x‖≤(μ.rnDeriv ν x).toReal := by
  rw [←Measure.withDensity_rnDeriv_eq μ ν h,ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hN
  filter_upwards [hN] with x hx
  by_cases h0 : μ.rnDeriv ν x=0
  · simp [h0]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hx h0)
theorem bounded_normal_density_integrable (μ ν : Measure (Point dim)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ≤ν) {N : Point dim→(Point dim→L[ℝ]ℝ)} (hm : Measurable N) (hN : ∀ᵐ x ∂μ,‖N x‖≤1) :
    Integrable (fun x=>(μ.rnDeriv ν x).toReal • N x) ν := by
  apply Integrable.of_bound (((Measure.measurable_rnDeriv _ _).ennreal_toReal.smul hm).aestronglyMeasurable) 1
  filter_upwards [bounded_normal_density_norm μ ν (Measure.absolutelyContinuous_of_le h) hN,
    Measure.rnDeriv_le_one_of_le h] with x hx hle
  exact hx.trans (by simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) hle)
theorem finite_projected_normal_measure_le (μ₁ μ₂ : Measure (Point dim))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (N₁ N₂ : Point dim→(Point dim→L[ℝ]ℝ))
    (hm₁ : Measurable N₁) (hm₂ : Measurable N₂)
    (hN₁ : ∀ᵐ x ∂μ₁,‖N₁ x‖=1) (hN₂ : ∀ᵐ x ∂μ₂,‖N₂ x‖≤1)
    (hEq : ∀ φ : Point dim→ℝ, ContDiff ℝ ∞ φ→HasCompactSupport φ→
       ∀ v : Point dim, (∫ x,φ x*N₁ x v ∂μ₁) = ∫ x,φ x*N₂ x v ∂μ₂) :
    μ₁≤μ₂ := by
  let ν := μ₁+μ₂
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ₁+μ₂))
  have h₁ : μ₁≤ν:=Measure.le_add_right le_rfl
  have h₂ : μ₂≤ν:=Measure.le_add_left le_rfl
  let f₁ := fun x=>(μ₁.rnDeriv ν x).toReal • N₁ x
  let f₂ := fun x=>(μ₂.rnDeriv ν x).toReal • N₂ x
  have hi₁ := unit_normal_density_integrable μ₁ ν h₁ hm₁ hN₁
  have hi₂ := bounded_normal_density_integrable μ₂ ν h₂ hm₂ hN₂
  have hA : f₁=ᵐ[ν] f₂ := by
    apply ae_eq_of_integral_contDiff_smul_eq hi₁.locallyIntegrable hi₂.locallyIntegrable
    intro φ hφ hC
    obtain ⟨M,hM⟩:=(hC.isCompact.image hφ.continuous).isBounded.exists_norm_le
    have hB (x : Point dim) : ‖φ x‖≤max M 0 := by
      by_cases hx : x∈tsupport φ
      · exact (hM _ (mem_image_of_mem φ hx)).trans (le_max_left _ _)
      · have hz : φ x=0 := Function.notMem_support.mp (fun h=>hx (subset_tsupport _ h))
        rw [hz,norm_zero]
        exact le_max_right _ _
    have hJ₁ : Integrable (fun x=>φ x • f₁ x) ν := by
      apply Integrable.of_bound (hφ.continuous.aestronglyMeasurable.smul hi₁.aestronglyMeasurable) (max M 0)
      filter_upwards [unit_normal_density_norm μ₁ ν (Measure.absolutelyContinuous_of_le h₁) hN₁,
        Measure.rnDeriv_le_one_of_le h₁] with x hx hle
      rw [norm_smul,show ‖f₁ x‖=(μ₁.rnDeriv ν x).toReal from hx]
      have H : (μ₁.rnDeriv ν x).toReal≤1 := by simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) hle
      exact (mul_le_of_le_one_right (norm_nonneg _) H).trans (hB x)
    have hJ₂ : Integrable (fun x=>φ x • f₂ x) ν := by
      apply Integrable.of_bound (hφ.continuous.aestronglyMeasurable.smul hi₂.aestronglyMeasurable) (max M 0)
      filter_upwards [bounded_normal_density_norm μ₂ ν (Measure.absolutelyContinuous_of_le h₂) hN₂,
        Measure.rnDeriv_le_one_of_le h₂] with x hx hle
      rw [norm_smul]
      have hx' : ‖f₂ x‖≤(μ₂.rnDeriv ν x).toReal := hx
      have H : (μ₂.rnDeriv ν x).toReal≤1 := by simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) hle
      exact (mul_le_mul_of_nonneg_left (hx'.trans H) (norm_nonneg _)).trans_eq (mul_one _) |>.trans (hB x)
    apply ContinuousLinearMap.ext
    intro v
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ x,φ x • f₁ x ∂ν) = (ContinuousLinearMap.apply ℝ ℝ v) (∫ x,φ x • f₂ x ∂ν)
    rw [←(ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hJ₁,
      ←(ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hJ₂]
    change (∫ x,(φ x • f₁ x) v ∂ν)=∫ x,(φ x • f₂ x) v ∂ν
    simp only [f₁,f₂,ContinuousLinearMap.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (φ _) _ _]
    change (∫ x,(μ₁.rnDeriv ν x).toReal • (φ x*N₁ x v) ∂ν)=∫ x,(μ₂.rnDeriv ν x).toReal • (φ x*N₂ x v) ∂ν
    rw [integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le h₁),integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le h₂)]
    exact hEq φ hφ hC v
  have hRN : ∀ᵐ x ∂ν,μ₁.rnDeriv ν x≤μ₂.rnDeriv ν x := by
    filter_upwards [hA,unit_normal_density_norm μ₁ ν (Measure.absolutelyContinuous_of_le h₁) hN₁,
      bounded_normal_density_norm μ₂ ν (Measure.absolutelyContinuous_of_le h₂) hN₂,
      Measure.rnDeriv_lt_top μ₁ ν,Measure.rnDeriv_lt_top μ₂ ν] with x hx h1 h2 ht1 ht2
    exact (ENNReal.toReal_le_toReal ht1.ne ht2.ne).mp (h1.symm.le.trans ((congrArg norm hx).le.trans h2))
  rw [←Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h₁),
    ←Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h₂)]
  exact withDensity_mono hRN

#print axioms bounded_normal_density_norm
#print axioms bounded_normal_density_integrable
#print axioms finite_projected_normal_measure_le
end RobinFull
