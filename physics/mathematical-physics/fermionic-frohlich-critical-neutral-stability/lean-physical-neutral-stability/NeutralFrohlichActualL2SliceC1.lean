import NeutralFrohlichActualL2SliceSmooth

/-! Strong continuity of the actual Hilbert derivative in operator
norm follows from compactly supported derivative uniform continuity
and the genuine compact L² norm bound. Thus the literal slice is C¹. -/
noncomputable section
open Set Filter MeasureTheory
namespace NeutralFrohlichGram
variable {U V E : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure V} [IsFiniteMeasureOnCompacts μ]

theorem jointDerivativeCLM_continuous (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Continuous (jointDerivativeCLM (μ:=μ) F hf hc) := by
  let K := jointSupportProjection F
  have hK : IsCompact K := jointSupportProjection_compact F hc
  let C : ℝ := 1+√(μ.real K)
  have hC : 0<C := by dsimp [C]; positivity
  refine (Metric.continuous_iff (f:=jointDerivativeCLM (μ:=μ) F hf hc)).mpr ?_
  intro y ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (compact_derivative_uniformContinuous F hf hc)
    (ε/(2*C)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro z hz
  let T := jointDerivativeCLM (μ:=μ) F hf hc z-jointDerivativeCLM (μ:=μ) F hf hc y
  have hT : ‖T‖≤ε/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    let a := jointDerivativeCLM (μ:=μ) F hf hc z u
    let b := jointDerivativeCLM (μ:=μ) F hf hc y u
    have hAE : ∀ᵐ t ∂μ, ‖(a-b : Lp E 2 μ) t‖≤K.indicator (fun _=> ε/(2*C)*‖u‖) t := by
      filter_upwards [jointDerivativeCLM_ae (μ:=μ) F hf hc z u,jointDerivativeCLM_ae (μ:=μ) F hf hc y u,
        Lp.coeFn_sub a b] with t ha hb hab
      rw [hab,Pi.sub_apply]
      change (a:V→E) t = jointPartial F z u t at ha
      change (b:V→E) t = jointPartial F y u t at hb
      rw [ha,hb]
      by_cases ht : t∈K
      · rw [indicator_of_mem ht]
        have hzt : dist (z,t) (y,t)<δ := by
          simpa [Prod.dist_eq,max_eq_left dist_nonneg] using hz
        have hDiff : ‖fderiv ℝ F (z,t)-fderiv ℝ F (y,t)‖≤ε/(2*C) := by
          have hh := h hzt
          simpa [dist_eq_norm] using hh.le
        unfold jointPartial
        rw [←ContinuousLinearMap.sub_apply]
        refine ((fderiv ℝ F (z,t)-fderiv ℝ F (y,t)).le_opNorm (u,0)).trans ?_
        rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right hDiff (norm_nonneg _)
      · rw [indicator_of_notMem ht]
        simp [jointPartial,(joint_support_outside F z t ht).2,(joint_support_outside F y t ht).2]
    have hB := actual_L2_norm_bound_compact (a-b) hK (by positivity : 0≤ε/(2*C)*‖u‖) hAE
    change ‖a-b‖≤ε/2*‖u‖
    refine hB.trans ?_
    have hS : √(μ.real K)≤C := by dsimp [C];linarith
    calc
      _≤(ε/(2*C)*‖u‖)*C := mul_le_mul_of_nonneg_left hS (by positivity)
      _=ε/2*‖u‖:=by field_simp [hC.ne']
  change ‖T‖<ε
  exact hT.trans_lt (by linarith)

theorem jointSliceL2_contDiff (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ContDiff ℝ 1 (jointSliceL2 (μ:=μ) F hf.continuous hc) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (jointSliceL2_hasFDerivAt (μ:=μ) F hf hc y).differentiableAt,?_⟩
  have he : fderiv ℝ (jointSliceL2 (μ:=μ) F hf.continuous hc) = jointDerivativeCLM (μ:=μ) F hf hc :=
    funext fun y => (jointSliceL2_hasFDerivAt (μ:=μ) F hf hc y).fderiv
  simpa only [he] using jointDerivativeCLM_continuous (μ:=μ) F hf hc

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.jointDerivativeCLM_continuous
#print axioms NeutralFrohlichGram.jointSliceL2_contDiff
