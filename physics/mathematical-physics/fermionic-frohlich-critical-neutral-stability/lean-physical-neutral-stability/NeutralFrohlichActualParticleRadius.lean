import NeutralFrohlichActualAllSingularIntegrability

/-! Actual cut-off radius cost is integrable on the smooth compact
particle core, also at possible configurations arbitrarily close to
a collision. The null collision set is not used for a false pointwise
inverse formula. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_particle_mass_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun X=>‖ψ X‖^2) (particleVolume ι) := by
  rw [particleVolume_eq_volume]
  exact (hψ.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (hc.norm.comp_left (g:=fun y:ℝ=>y^2) (by norm_num))

theorem reciprocal_local_radius_eq_max {c0 α d : ℝ} (hc0 : 0<c0) (hα : 0<α) (hd : 0<d) :
    (localRadius c0 α d)⁻¹ = max (globalRadius c0 α)⁻¹ (4*d⁻¹) := by
  have hR := globalRadius_pos hc0 hα
  have he : (d/4)⁻¹=4*d⁻¹ := by field_simp [hd.ne']
  unfold localRadius
  by_cases h:globalRadius c0 α≤d/4
  · rw [min_eq_left h,max_eq_left]
    rw [←he]
    exact inv_anti₀ hR h
  · have hh := le_of_not_ge h
    rw [min_eq_right hh,he,max_eq_right]
    rw [←he]
    exact inv_anti₀ (by positivity : 0<d/4) hh

theorem actual_particle_radius_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (c0 α : ℝ) (hc0 : 0<c0) (hα : 0<α) :
    Integrable (fun X=>frameRadiusCost X c0 α*‖ψ X‖^2) (particleVolume ι) := by
  let W (i : ι) (X : ι→PhysSpace) : ℝ := fullPenalty (reciprocalSquareWeights X) i
  let R := (globalRadius c0 α)⁻¹
  let f (i : ι) (X : ι→PhysSpace) := max R (4*Real.sqrt (W i X))*‖ψ X‖^2
  have hR : 0≤R := inv_nonneg.mpr (globalRadius_pos hc0 hα).le
  have hW (i : ι) (X : ι→PhysSpace) : 0≤W i X := by unfold W; positivity
  have hM:=actual_particle_mass_integrable ψ hψ hc
  have hI (i : ι) : Integrable (fun X=>W i X*‖ψ X‖^2) (particleVolume ι) :=
    actual_nearest_weight_integrable ψ hψ hc i Finset.univ
  have hf (i : ι) : Integrable (f i) (particleVolume ι) := by
    have hMi : Measurable (W i) := finite_inverse_square_sup_measurable i (Finset.univ.erase i)
    have hB := (hM.const_mul (R+4)).add ((hI i).const_mul 4)
    apply hB.mono'
    · exact ((measurable_const.max ((Real.continuous_sqrt.measurable.comp hMi).const_mul 4)).mul
        (hψ.continuous.norm.pow 2).measurable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro X
      have hS := Real.sqrt_nonneg (W i X)
      have hS2 := Real.sq_sqrt (hW i X)
      have hs : Real.sqrt (W i X)≤1+W i X := by nlinarith [sq_nonneg (Real.sqrt (W i X)-1)]
      have hh : max R (4*Real.sqrt (W i X))≤R+4+4*W i X := max_le (by linarith [hW i X]) (by linarith)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]
      have h := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖ψ X‖)
      change f i X ≤ (R+4)*‖ψ X‖^2+4*(W i X*‖ψ X‖^2)
      unfold f
      linarith only [h]
  apply (integrable_finset_sum _ fun i _=>hf i).congr
  filter_upwards [particleVolume_collision_free (ι:=ι)] with X hX
  unfold frameRadiusCost
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold f R W
  rw [real_fullPenalty_eq_actual_nearest X hX i,Real.sqrt_sq_eq_abs,
    abs_of_pos (inv_pos.mpr (nearestSeparation_pos X hX i)),
    reciprocal_local_radius_eq_max hc0 hα (nearestSeparation_pos X hX i)]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_particle_mass_integrable
#print axioms NeutralFrohlichGram.reciprocal_local_radius_eq_max
#print axioms NeutralFrohlichGram.actual_particle_radius_integrable
