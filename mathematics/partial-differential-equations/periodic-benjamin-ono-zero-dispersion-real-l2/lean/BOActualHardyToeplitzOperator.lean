import BOActualScaledDerivativeResolvent

/-! Actual (possibly unbounded-symbol) Toeplitz operator
Tφ f=Π(φ f) on the actual weighted Hardy domain, with a genuine
continuous core representative and actual L² projection. Linearity,
real-symbol symmetry and the arbitrarily small relative derivative
bound are proved without treating φ as bounded. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousMap ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_Hardy_domain_continuous_add (f g:D):
    actualHardyDomainContinuous T (f+g)=actualHardyDomainContinuous T f+actualHardyDomainContinuous T g := by
  apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) μ
  rw [map_add,actual_Hardy_domain_continuous_L2 T,actual_Hardy_domain_continuous_L2 T,actual_Hardy_domain_continuous_L2 T]
  rfl

theorem actual_Hardy_domain_continuous_smul (c:ℂ) (f:D):
    actualHardyDomainContinuous T (c • f)=c • actualHardyDomainContinuous T f := by
  apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) μ
  rw [map_smul,actual_Hardy_domain_continuous_L2 T,actual_Hardy_domain_continuous_L2 T]
  rfl

def actualHardyToeplitzProduct (φ:L) (f:D):L:=
  actualBoundedCoreMultiplier μ (actualHardyDomainContinuous T f)
    (actualHardyDomainContinuous T f).continuous.measurable.aestronglyMeasurable
    ‖actualHardyDomainContinuous T f‖ (norm_nonneg _) (ae_of_all _ fun x=>ContinuousMap.norm_coe_le_norm _ x) φ

theorem actual_Hardy_Toeplitz_product_ae (φ:L) (f:D):
    actualHardyToeplitzProduct T φ f=ᵐ[μ](fun x=>φ x*actualHardyDomainContinuous T f x) := by
  let F:=actualHardyDomainContinuous T f
  unfold actualHardyToeplitzProduct
  have he:=actual_core_multiplier_apply μ F F.continuous.measurable.aestronglyMeasurable ‖F‖
    (norm_nonneg _) (ae_of_all _ fun x=>ContinuousMap.norm_coe_le_norm F x) (fun x=>φ x) (Lp.memLp φ)
  rw [Lp.toLp_coeFn] at he
  rw [he]
  exact MemLp.coeFn_toLp _

def actualHardyToeplitz (φ:L):D→ₗ[ℂ]H where
  toFun f:=(actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f)
  map_add' f g:=by
    rw [←map_add]
    congr 1
    apply Lp.ext
    filter_upwards [actual_Hardy_Toeplitz_product_ae T φ (f+g),actual_Hardy_Toeplitz_product_ae T φ f,
      actual_Hardy_Toeplitz_product_ae T φ g,Lp.coeFn_add (actualHardyToeplitzProduct T φ f) (actualHardyToeplitzProduct T φ g)]
      with x h1 h2 h3 h4
    rw [h1,h4]
    change φ x*actualHardyDomainContinuous T (f+g) x=actualHardyToeplitzProduct T φ f x+actualHardyToeplitzProduct T φ g x
    rw [actual_Hardy_domain_continuous_add T,h2,h3]
    simp [mul_add]
  map_smul' c f:=by
    rw [←map_smul]
    congr 1
    apply Lp.ext
    filter_upwards [actual_Hardy_Toeplitz_product_ae T φ (c • f),actual_Hardy_Toeplitz_product_ae T φ f,
      Lp.coeFn_smul c (actualHardyToeplitzProduct T φ f)] with x h1 h2 h3
    change _=(c • actualHardyToeplitzProduct T φ f) x
    rw [h1,h3]
    change φ x*actualHardyDomainContinuous T (c • f) x=c*(actualHardyToeplitzProduct T φ f x)
    rw [actual_Hardy_domain_continuous_smul T,h2]
    simp [smul_eq_mul,mul_left_comm]

theorem actual_Hardy_Toeplitz_norm (φ:L) (f:D):
    ‖actualHardyToeplitz T φ f‖≤‖actualHardyDomainContinuous T f‖*‖φ‖ := by
  let F:=actualHardyDomainContinuous T f
  let P: L→L[ℂ]H:=(actualHardySpace T).orthogonalProjection
  have hp:‖P‖≤1:=Submodule.orthogonalProjection_norm_le _
  have hm:‖actualBoundedCoreMultiplier μ F F.continuous.measurable.aestronglyMeasurable ‖F‖
    (norm_nonneg _) (ae_of_all _ fun x=>ContinuousMap.norm_coe_le_norm F x)‖≤‖F‖:=
    actual_core_multiplier_opNorm μ F F.continuous.measurable.aestronglyMeasurable ‖F‖
      (norm_nonneg _) (ae_of_all _ fun x=>ContinuousMap.norm_coe_le_norm F x)
  change ‖P (actualHardyToeplitzProduct T φ f)‖≤_
  calc
    _≤‖P‖*‖actualHardyToeplitzProduct T φ f‖:=P.le_opNorm _
    _≤1*‖actualHardyToeplitzProduct T φ f‖:=mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _=‖actualHardyToeplitzProduct T φ f‖:=one_mul _
    _≤_:=by
      unfold actualHardyToeplitzProduct
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem actual_Hardy_Toeplitz_relative_D (φ:L) (ε:ℝ) (hε:0<ε):
    ∃ C≥0,∀ f:D,‖actualHardyToeplitz T φ f‖≤C*‖(f:H)‖+ε*‖actualHardyDerivative T f‖ := by
  let δ:=ε/(‖φ‖+1)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨C,hC,hBound⟩:=actual_Hardy_domain_relative_D_estimate T δ hδ
  refine ⟨C*‖φ‖,by positivity,fun f=>?_⟩
  have h:= (actual_Hardy_Toeplitz_norm T φ f).trans
    (mul_le_mul_of_nonneg_right (hBound f) (norm_nonneg _))
  have hδφ:δ*‖φ‖≤ε:=by
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<‖φ‖+1)).mpr
    nlinarith only [hε]
  calc
    _≤(C*‖φ‖)*‖(f:H)‖+(δ*‖φ‖)*‖actualHardyDerivative T f‖:=by
      convert h using 1 <;> ring
    _≤_:=add_le_add_left (mul_le_mul_of_nonneg_right hδφ (norm_nonneg _)) _

theorem actual_Hardy_Toeplitz_real_symmetry (φ:L) (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (f g:D):
    inner ℂ (actualHardyToeplitz T φ f) (g:H)=inner ℂ (f:H) (actualHardyToeplitz T φ g) := by
  change inner ℂ ((actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ f)) (g:H)=
    inner ℂ (f:H) ((actualHardySpace T).orthogonalProjection (actualHardyToeplitzProduct T φ g))
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,Submodule.inner_orthogonalProjection_eq_of_mem_left,
    L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actual_Hardy_Toeplitz_product_ae T φ f,actual_Hardy_Toeplitz_product_ae T φ g,
    actual_Hardy_domain_continuous_ae T f,actual_Hardy_domain_continuous_ae T g,hφ] with x hf hg hf' hg' hr
  change inner ℂ (actualHardyToeplitzProduct T φ f x) ((g:H).1 x)=
    inner ℂ ((f:H).1 x) (actualHardyToeplitzProduct T φ g x)
  rw [hf,hg,hf',hg',RCLike.inner_apply',RCLike.inner_apply',map_mul,hr]
  ring

#print axioms BOActual.actual_Hardy_domain_continuous_add
#print axioms BOActual.actual_Hardy_domain_continuous_smul
#print axioms BOActual.actual_Hardy_Toeplitz_product_ae
#print axioms BOActual.actualHardyToeplitz
#print axioms BOActual.actual_Hardy_Toeplitz_norm
#print axioms BOActual.actual_Hardy_Toeplitz_relative_D
#print axioms BOActual.actual_Hardy_Toeplitz_real_symmetry
end BOActual
