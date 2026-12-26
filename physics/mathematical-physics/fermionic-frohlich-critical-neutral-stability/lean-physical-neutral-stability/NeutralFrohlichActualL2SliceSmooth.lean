import NeutralFrohlichActualL2SliceDifferential

/-! Strong differentiability of the genuine L² joint slices: a
uniform pointwise remainder on the fixed compact projection of
the original state and derivative supports controls the L² error.
The derivative is the previously constructed actual partial CLM. -/
noncomputable section
open Set Filter MeasureTheory Asymptotics
namespace NeutralFrohlichGram
variable {U V E : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure V} [IsFiniteMeasureOnCompacts μ]

theorem actual_L2_norm_bound_compact (f : Lp E 2 μ) {K : Set V} (hK : IsCompact K)
    {C : ℝ} (hC : 0≤C)
    (h : ∀ᵐ t ∂μ, ‖f t‖≤K.indicator (fun _=>C) t) :
    ‖f‖≤C*√(μ.real K) := by
  have hM := (Lp.memLp f).integrable_norm_pow (p:=2) (by decide)
  have hI : Integrable (K.indicator (fun _ : V=>C^2)) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_ne_top)
  have hAE : ∀ᵐ t ∂μ, ‖f t‖^2≤K.indicator (fun _ : V=>C^2) t := by
    filter_upwards [h] with t ht
    by_cases htK : t∈K
    · rw [indicator_of_mem htK] at ht ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) ht _
    · rw [indicator_of_notMem htK] at ht ⊢
      have hz : ‖f t‖=0 := le_antisymm ht (norm_nonneg _)
      simp [hz]
  have hInt := integral_mono_ae hM hI hAE
  rw [integral_indicator_const _ hK.measurableSet,smul_eq_mul] at hInt
  have hNorm : ‖f‖^2=∫ t,‖f t‖^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [←hNorm] at hInt
  have hS : (C*√(μ.real K))^2=C^2*μ.real K := by
    rw [mul_pow,Real.sq_sqrt measureReal_nonneg]
  have hPos : 0≤C*√(μ.real K) := by positivity
  rw [←abs_of_nonneg (norm_nonneg f),←abs_of_nonneg hPos]
  exact sq_le_sq.mp (by rw [hS]; linarith)

def jointSupportProjection (F : U×V→E) : Set V :=
  Prod.snd '' (tsupport F ∪ tsupport (fderiv ℝ F))

theorem jointSupportProjection_compact (F : U×V→E) (hc : HasCompactSupport F) :
    IsCompact (jointSupportProjection F) :=
  (hc.union (hc.fderiv ℝ)).image continuous_snd

theorem joint_support_outside (F : U×V→E) (y : U) (t : V)
    (ht : t∉jointSupportProjection F) : F (y,t)=0 ∧ fderiv ℝ F (y,t)=0 := by
  constructor
  · by_contra hn
    exact ht ⟨(y,t),Or.inl (subset_tsupport _ hn),rfl⟩
  · by_contra hn
    exact ht ⟨(y,t),Or.inr (subset_tsupport _ hn),rfl⟩

theorem jointSliceL2_hasFDerivAt (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (y : U) :
    HasFDerivAt (jointSliceL2 (μ:=μ) F hf.continuous hc) (jointDerivativeCLM F hf hc y) y := by
  let K := jointSupportProjection F
  have hK : IsCompact K := jointSupportProjection_compact F hc
  let C : ℝ := 1+√(μ.real K)
  have hC : 0<C := by dsimp [C]; positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hrem⟩ := compact_uniform_first_order_remainder F hf hc (ε/C) (div_pos hε hC)
  filter_upwards [Metric.ball_mem_nhds (0:U) hδ] with u hu
  have hu' : ‖u‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hu
  let a := jointSliceL2 (μ:=μ) F hf.continuous hc (y+u)
  let b := jointSliceL2 (μ:=μ) F hf.continuous hc y
  let c := jointDerivativeCLM (μ:=μ) F hf hc y u
  have hAE : ∀ᵐ t ∂μ, ‖(a-b-c : Lp E 2 μ) t‖≤K.indicator (fun _=> (ε/C)*‖u‖) t := by
    filter_upwards [(joint_slice_memLp (μ:=μ) F hf.continuous hc (y+u)).coeFn_toLp,
      (joint_slice_memLp (μ:=μ) F hf.continuous hc y).coeFn_toLp,
      jointDerivativeCLM_ae (μ:=μ) F hf hc y u,Lp.coeFn_sub a b,Lp.coeFn_sub (a-b) c] with t h1 h2 h3 h4 h5
    rw [h5,Pi.sub_apply,h4,Pi.sub_apply]
    change (a : V→E) t = F (y+u,t) at h1
    change (b : V→E) t = F (y,t) at h2
    rw [h1,h2,h3]
    by_cases ht : t∈K
    · rw [indicator_of_mem ht]
      have he : (y+u,t)-(y,t)=(u,0) := by ext <;> simp
      have he' : ‖(y+u,t)-(y,t)‖=‖u‖ := by rw [he,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      have hr := hrem (y,t) (y+u,t) (he' ▸ hu')
      rw [he',he] at hr
      exact hr
    · rw [indicator_of_notMem ht]
      have h0 := joint_support_outside F y t ht
      have h0' := joint_support_outside F (y+u) t ht
      simp [jointPartial,h0.1,h0.2,h0'.1]
  have h := actual_L2_norm_bound_compact (a-b-c) hK (by positivity : 0≤(ε/C)*‖u‖) hAE
  change ‖a-b-c‖≤ε*‖u‖
  refine h.trans ?_
  have hS : √(μ.real K)≤C := by dsimp [C]; linarith
  calc
    _≤((ε/C)*‖u‖)*C:=mul_le_mul_of_nonneg_left hS (by positivity)
    _=ε*‖u‖:=by field_simp [hC.ne']

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_L2_norm_bound_compact
#print axioms NeutralFrohlichGram.jointSliceL2_hasFDerivAt
