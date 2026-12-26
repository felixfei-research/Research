import NeutralFrohlichActualUniformDifferential

/-! Actual Hilbert slice derivative candidate of a smooth compact
joint state. Finite-dimensional probe coordinates give a continuous
linear operator into L², built from the pointwise derivative. -/
noncomputable section
open Set Filter MeasureTheory
namespace NeutralFrohlichGram
variable {U V E : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure V} [IsFiniteMeasureOnCompacts μ]

theorem joint_slice_compact (F : U×V→E) (hc : HasCompactSupport F) (y : U) :
    HasCompactSupport (fun t : V => F (y,t)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd) ?_
  intro t ht
  exact ⟨(y,t),subset_tsupport _ ht,rfl⟩

theorem joint_slice_memLp (F : U×V→E) (hf : Continuous F) (hc : HasCompactSupport F) (y : U) :
    MemLp (fun t : V => F (y,t)) 2 μ :=
  (hf.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (joint_slice_compact F hc y)

def jointSliceL2 (F : U×V→E) (hf : Continuous F) (hc : HasCompactSupport F) (y : U) : Lp E 2 μ :=
  (joint_slice_memLp (μ:=μ) F hf hc y).toLp _

def jointPartial (F : U×V→E) (y : U) (u : U) (t : V) : E :=
  fderiv ℝ F (y,t) (u,0)

theorem joint_partial_continuous (F : U×V→E) (hf : ContDiff ℝ 1 F) (y : U) (u : U) :
    Continuous (jointPartial F y u) :=
  ((hf.continuous_fderiv le_rfl).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const

theorem joint_partial_compact (F : U×V→E) (hc : HasCompactSupport F) (y : U) (u : U) :
    HasCompactSupport (jointPartial F y u) := by
  refine HasCompactSupport.of_support_subset_isCompact ((hc.fderiv ℝ).image continuous_snd) ?_
  intro t ht
  refine ⟨(y,t),subset_tsupport _ ?_,rfl⟩
  intro hz
  exact ht (by simp [jointPartial,hz])

theorem joint_partial_memLp (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (y : U) (u : U) : MemLp (jointPartial F y u) 2 μ :=
  (joint_partial_continuous F hf y u).memLp_of_hasCompactSupport (joint_partial_compact F hc y u)

def jointPartialL2 (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (y : U) (u : U) : Lp E 2 μ :=
  (joint_partial_memLp (μ:=μ) F hf hc y u).toLp _

def jointDerivativeLinear (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (y : U) : U→ₗ[ℝ] Lp E 2 μ where
  toFun := jointPartialL2 F hf hc y
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(joint_partial_memLp (μ:=μ) F hf hc y (u+v)).coeFn_toLp,
      (joint_partial_memLp (μ:=μ) F hf hc y u).coeFn_toLp,
      (joint_partial_memLp (μ:=μ) F hf hc y v).coeFn_toLp,
      Lp.coeFn_add (jointPartialL2 (μ:=μ) F hf hc y u) (jointPartialL2 (μ:=μ) F hf hc y v)] with t huv hu hv hh
    change _ = _ at hh
    change _ = _ at huv
    rw [hh,Pi.add_apply]
    change (jointPartialL2 (μ:=μ) F hf hc y (u+v)) t =
      (jointPartialL2 (μ:=μ) F hf hc y u) t+(jointPartialL2 (μ:=μ) F hf hc y v) t
    simp only [jointPartialL2]
    rw [huv,hu,hv]
    unfold jointPartial
    rw [show ((u+v,0):U×V)=(u,0)+(v,0) by simp]
    exact map_add _ _ _
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(joint_partial_memLp (μ:=μ) F hf hc y (c • u)).coeFn_toLp,
      (joint_partial_memLp (μ:=μ) F hf hc y u).coeFn_toLp,
      Lp.coeFn_smul c (jointPartialL2 (μ:=μ) F hf hc y u)] with t hcu hu hh
    change (jointPartialL2 (μ:=μ) F hf hc y (c • u)) t =
      ((c • jointPartialL2 (μ:=μ) F hf hc y u : Lp E 2 μ) : V→E) t
    rw [hh,Pi.smul_apply]
    change (jointPartialL2 (μ:=μ) F hf hc y (c • u)) t = c • (jointPartialL2 (μ:=μ) F hf hc y u) t
    simp only [jointPartialL2]
    rw [hcu,hu]
    unfold jointPartial
    rw [show ((c • u,0):U×V)=c • (u,0) by simp]
    exact map_smul _ _ _

def jointDerivativeCLM (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (y : U) : U→L[ℝ] Lp E 2 μ :=
  ⟨jointDerivativeLinear F hf hc y,(jointDerivativeLinear (μ:=μ) F hf hc y).continuous_of_finiteDimensional⟩

theorem jointDerivativeCLM_ae (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (y : U) (u : U) : (jointDerivativeCLM (μ:=μ) F hf hc y u : V→E) =ᵐ[μ] jointPartial F y u :=
  (joint_partial_memLp (μ:=μ) F hf hc y u).coeFn_toLp

theorem jointDerivativeCLM_norm (F : U×V→E) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (y : U) (u : U) : ‖jointDerivativeCLM (μ:=μ) F hf hc y u‖^2=∫ t,‖jointPartial F y u t‖^2 ∂μ :=
  lp_sq_norm_actual_integral _ (joint_partial_memLp F hf hc y u)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.joint_slice_memLp
#print axioms NeutralFrohlichGram.joint_partial_memLp
#print axioms NeutralFrohlichGram.jointDerivativeCLM_ae
#print axioms NeutralFrohlichGram.jointDerivativeCLM_norm
